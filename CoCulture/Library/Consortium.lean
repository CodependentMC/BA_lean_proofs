module

public import CoCulture.Library.MassAction
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# Consortia: networks whose reactions belong to single strains

The species of a consortium are strain species `X` and mediators `M`. A strain species
is a strain itself or one of its phenotypes; `strainOf` records the strain. Every
reaction either *belongs* to a strain through its *source*, or involves no strain
species at all:

* the source is the only strain species among the reactants and has coefficient `1`,
  and every strain species produced by the reaction belongs to the same strain;
* a *free* reaction has no strain species among its reactants or products.

Under these conditions, rescaling all species of strain `s` by `w s` multiplies the
flux of every reaction of `s` by `w s` and leaves free reactions unchanged. This is
the main property of the kinetics that the lower bound uses.

A *state class* requires the derivatives of the strain species to be nonnegative or zero,
and those of the mediators to be nonnegative or zero. Non-declining states, equilibria,
and quasi-steady states are state classes. Co-dependence is defined for every state class.
-/

@[expose] public section


open scoped NNReal

namespace CoCulture

/-- A constraint on the derivatives of a group of species. -/
inductive Trend where
  /-- Every derivative is nonnegative. -/
  | nondecreasing
  /-- Every derivative is zero. -/
  | constant

namespace Trend

/-- The derivative `v` satisfies the constraint. -/
def Holds : Trend → ℝ → Prop
  | nondecreasing, v => 0 ≤ v
  | constant, v => v = 0

theorem Holds.nonneg {τ : Trend} {v : ℝ} (h : τ.Holds v) : 0 ≤ v := by
  cases τ with
  | nondecreasing => exact h
  | constant => exact h.ge

theorem holds_zero (τ : Trend) : τ.Holds 0 := by
  cases τ with
  | nondecreasing => exact le_rfl
  | constant => rfl

theorem Holds.mul_left {τ : Trend} {a v : ℝ} (h : τ.Holds v) (ha : 0 ≤ a) :
    τ.Holds (a * v) := by
  cases τ with
  | nondecreasing => exact mul_nonneg ha h
  | constant =>
    show a * v = 0
    rw [show v = 0 from h, mul_zero]

end Trend

/-- A state class: nonnegative configurations whose strain species follow `strains` and whose
mediators follow `chemicals`. -/
structure StateClass where
  /-- The constraint on the derivatives of the strain species. -/
  strains : Trend
  /-- The constraint on the derivatives of the mediators. -/
  chemicals : Trend

namespace StateClass

/-- Non-declining states: no derivative is negative. -/
def nonDeclining : StateClass := ⟨.nondecreasing, .nondecreasing⟩

/-- Equilibria: every derivative vanishes. -/
def equilibrium : StateClass := ⟨.constant, .constant⟩

/-- Quasi-steady states: the mediators are at steady state, and no strain species
declines. -/
def quasiSteady : StateClass := ⟨.nondecreasing, .constant⟩

end StateClass

/-- A chemical reaction network on strain species `X` and mediators `M` in which every
reaction either belongs to the strain of its source or involves no strain species. -/
structure Consortium (S X M ι : Type*) extends CRN (X ⊕ M) ι where
  /-- The strain of a strain species. -/
  strainOf : X → S
  /-- The strain species among the reactants, if any. -/
  source : ι → Option X
  reactant_source : ∀ r i, source r = some i → (reaction r).reactant (.inl i) = 1
  reactant_other : ∀ r i j, source r = some i → j ≠ i → (reaction r).reactant (.inl j) = 0
  product_source : ∀ r i j, source r = some i → (reaction r).product (.inl j) ≠ 0 →
    strainOf j = strainOf i
  reactant_free : ∀ r, source r = none → ∀ j, (reaction r).reactant (.inl j) = 0
  product_free : ∀ r, source r = none → ∀ j, (reaction r).product (.inl j) = 0

namespace Consortium

variable {S X M ι : Type*} (K : Consortium S X M ι)

/-- The strain to which a reaction belongs, if any. -/
def owner (r : ι) : Option S :=
  (K.source r).map K.strainOf

/-- Strain `s` is present in `c` if some species of `s` has positive concentration. -/
def Present (c : X ⊕ M → ℝ) (s : S) : Prop :=
  ∃ i, K.strainOf i = s ∧ 0 < c (.inl i)

/-- Every strain is present. -/
def AllAlive (c : X ⊕ M → ℝ) : Prop :=
  ∀ s, K.Present c s

/-- Every strain is absent. -/
def AllDead (c : X ⊕ M → ℝ) : Prop :=
  ∀ s, ¬ K.Present c s

/-- Some strain is present and some strain is absent. -/
def Mixed (c : X ⊕ M → ℝ) : Prop :=
  ¬ K.AllAlive c ∧ ¬ K.AllDead c

/-- Rescale every species of strain `s` by `w s`, keeping the mediators. -/
def rescale (w : S → ℝ) (c : X ⊕ M → ℝ) : X ⊕ M → ℝ
  | .inl i => w (K.strainOf i) * c (.inl i)
  | .inr p => c (.inr p)

section Dynamics

variable [Fintype X] [Fintype M] [Fintype ι]

/-- A configuration in the state class `C`: it is nonnegative, and the derivatives of its
strain species and of its mediators satisfy the constraints of `C`. -/
def InClass (C : StateClass) (c : X ⊕ M → ℝ) : Prop :=
  (∀ x, 0 ≤ c x) ∧ (∀ i, C.strains.Holds (K.drift c (.inl i))) ∧
    ∀ p, C.chemicals.Holds (K.drift c (.inr p))

/-- `C`-co-dependence: an all-alive state in `C` exists, and no state in `C` is mixed. -/
def Codependent (C : StateClass) : Prop :=
  (∃ c, K.InClass C c ∧ K.AllAlive c) ∧ ∀ c, K.InClass C c → ¬ K.Mixed c

/-- An all-alive non-declining state exists, and no non-declining state is mixed. -/
def NdsCodependent : Prop :=
  (∃ c, K.IsNonDeclining c ∧ K.AllAlive c) ∧ ∀ c, K.IsNonDeclining c → ¬ K.Mixed c

variable [DecidableEq S]

/-- The contribution of the reactions of strain `s` to the vector field. -/
noncomputable def ownedDrift (c : X ⊕ M → ℝ) (s : S) (x : X ⊕ M) : ℝ :=
  ∑ r, if K.owner r = some s then (K.reaction r).flux c * (K.reaction r).change x else 0

/-- The exchange vector of strain `s`: the net effect of its reactions on the mediators. -/
noncomputable def exchange (c : X ⊕ M → ℝ) (s : S) (p : M) : ℝ :=
  K.ownedDrift c s (.inr p)

/-- The contribution of the free reactions to the vector field. -/
noncomputable def freeDrift (c : X ⊕ M → ℝ) (x : X ⊕ M) : ℝ :=
  ∑ r, if (K.source r).isNone then (K.reaction r).flux c * (K.reaction r).change x else 0

/-- The free reactions deplete every present mediator: in a nonnegative configuration, a
mediator on which the free reactions have a nonnegative effect is absent. In a MIN or a
MIN-PS, the free reactions are the decays of the mediators. -/
def FreeDepletion : Prop :=
  ∀ c : X ⊕ M → ℝ, (∀ x, 0 ≤ c x) → ∀ p, 0 ≤ K.freeDrift c (.inr p) → c (.inr p) = 0

end Dynamics

/-! ### Fluxes of owned and free reactions -/

section Flux

variable [Fintype X] [Fintype M]

/-- The mediator part `z ^ a` of the monomial of a reaction. -/
noncomputable def chemMonomial (z : M → ℝ) (r : ι) : ℝ :=
  ∏ p, z p ^ ((K.reaction r).reactant (.inr p) : ℝ)

theorem monomial_of_source {r : ι} {i : X} (h : K.source r = some i) (c : X ⊕ M → ℝ) :
    monomial c (K.reaction r).reactant =
      c (.inl i) * K.chemMonomial (fun p => c (.inr p)) r := by
  rw [monomial, Fintype.prod_sum_type, chemMonomial]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [K.reactant_source r i h]
  · intro j _ hj
    simp [K.reactant_other r i j h hj]
  · simp

theorem monomial_of_free {r : ι} (h : K.source r = none) (c : X ⊕ M → ℝ) :
    monomial c (K.reaction r).reactant = K.chemMonomial (fun p => c (.inr p)) r := by
  rw [monomial, Fintype.prod_sum_type, chemMonomial]
  simp [K.reactant_free r h]

theorem flux_rescale_of_source {r : ι} {i : X} (h : K.source r = some i) (w : S → ℝ)
    (c : X ⊕ M → ℝ) :
    (K.reaction r).flux (K.rescale w c) = w (K.strainOf i) * (K.reaction r).flux c := by
  simp only [Reaction.flux, K.monomial_of_source h]
  simp [rescale]
  ring

theorem flux_rescale_of_free {r : ι} (h : K.source r = none) (w : S → ℝ) (c : X ⊕ M → ℝ) :
    (K.reaction r).flux (K.rescale w c) = (K.reaction r).flux c := by
  simp only [Reaction.flux, K.monomial_of_free h]
  simp [rescale]

omit [Fintype X] [Fintype M] in
/-- Only reactions of the strain of `j` change the concentration of `j`. -/
theorem source_of_change_ne_zero {r : ι} {j : X} (h : (K.reaction r).change (.inl j) ≠ 0) :
    ∃ i, K.source r = some i ∧ K.strainOf j = K.strainOf i := by
  cases hs : K.source r with
  | none =>
    exact absurd (by simp [Reaction.change, K.reactant_free r hs, K.product_free r hs]) h
  | some i =>
    refine ⟨i, rfl, ?_⟩
    by_cases hp : (K.reaction r).product (.inl j) = 0
    · by_cases hji : j = i
      · rw [hji]
      · exact absurd (by simp [Reaction.change, hp, K.reactant_other r i j hs hji]) h
    · exact K.product_source r i j hs hp

end Flux

/-! ### The vector field under rescaling -/

section Rescaling

variable [Fintype X] [Fintype M] [Fintype ι]

/-- Rescaling multiplies the derivative of every strain species by its strain's weight. -/
theorem drift_rescale_inl (w : S → ℝ) (c : X ⊕ M → ℝ) (j : X) :
    K.drift (K.rescale w c) (.inl j) = w (K.strainOf j) * K.drift c (.inl j) := by
  rw [CRN.drift, CRN.drift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hch : (K.reaction r).change (.inl j) = 0
  · simp [hch]
  · obtain ⟨i, hi, hj⟩ := K.source_of_change_ne_zero hch
    rw [K.flux_rescale_of_source hi, hj]
    ring

variable [DecidableEq S]

theorem drift_eq_ownedDrift_add_freeDrift [Fintype S] (c : X ⊕ M → ℝ) (x : X ⊕ M) :
    K.drift c x = ∑ s, K.ownedDrift c s x + K.freeDrift c x := by
  simp only [CRN.drift, ownedDrift, freeDrift]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases hs : K.source r with
  | none => simp [owner, hs]
  | some i => simp [owner, hs]

theorem ownedDrift_rescale (w : S → ℝ) (c : X ⊕ M → ℝ) (s : S) (x : X ⊕ M) :
    K.ownedDrift (K.rescale w c) s x = w s * K.ownedDrift c s x := by
  rw [ownedDrift, ownedDrift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases hs : K.source r with
  | none => simp [owner, hs]
  | some i =>
    by_cases hi : K.strainOf i = s
    · simp [owner, hs, hi, K.flux_rescale_of_source hs]
      ring
    · simp [owner, hs, hi]

omit [DecidableEq S] in
theorem freeDrift_rescale (w : S → ℝ) (c : X ⊕ M → ℝ) (x : X ⊕ M) :
    K.freeDrift (K.rescale w c) x = K.freeDrift c x := by
  refine Finset.sum_congr rfl fun r _ => ?_
  cases hs : K.source r with
  | none => simp [K.flux_rescale_of_free hs]
  | some i => simp

/-- Rescaling changes the derivative of a mediator by the weighted exchange vectors. -/
theorem drift_rescale_inr [Fintype S] (w : S → ℝ) (c : X ⊕ M → ℝ) (p : M) :
    K.drift (K.rescale w c) (.inr p) =
      K.drift c (.inr p) + ∑ s, (w s - 1) * K.exchange c s p := by
  rw [K.drift_eq_ownedDrift_add_freeDrift, K.drift_eq_ownedDrift_add_freeDrift,
    K.freeDrift_rescale]
  simp only [K.ownedDrift_rescale, exchange, sub_mul, one_mul, Finset.sum_sub_distrib]
  ring

/-- The derivative of a strain species only involves the reactions of its strain. -/
theorem drift_inl_eq_ownedDrift [Fintype S] (c : X ⊕ M → ℝ) (j : X) :
    K.drift c (.inl j) = K.ownedDrift c (K.strainOf j) (.inl j) := by
  rw [K.drift_eq_ownedDrift_add_freeDrift]
  have free : K.freeDrift c (.inl j) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    cases hs : K.source r with
    | none => simp [Reaction.change, K.reactant_free r hs, K.product_free r hs]
    | some i => simp
  rw [free, add_zero, Finset.sum_eq_single (K.strainOf j)]
  · intro s _ hs
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hch : (K.reaction r).change (.inl j) = 0
    · simp [hch]
    · obtain ⟨i, hi, hj⟩ := K.source_of_change_ne_zero hch
      have : K.owner r ≠ some s := by simp [owner, hi, ← hj, Ne.symm hs]
      simp [this]
  · simp

/-- No strain decreases an absent mediator. -/
theorem exchange_nonneg_of_eq_zero {c : X ⊕ M → ℝ} (hc : ∀ x, 0 ≤ c x) {p : M}
    (hp : c (.inr p) = 0) (s : S) : 0 ≤ K.exchange c s p := by
  simp only [exchange, ownedDrift]
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact (K.reaction r).flux_mul_change_nonneg hc hp
  · exact le_rfl

end Rescaling

/-! ### State classes -/

section StateClasses

variable [Fintype X] [Fintype M] [Fintype ι] {C : StateClass} {c : X ⊕ M → ℝ}

/-- Every state class consists of non-declining states. -/
theorem InClass.isNonDeclining {K : Consortium S X M ι} (h : K.InClass C c) :
    K.IsNonDeclining c :=
  ⟨h.1, fun
    | .inl i => (h.2.1 i).nonneg
    | .inr p => (h.2.2 p).nonneg⟩

/-- Every state class contains the equilibria. -/
theorem inClass_of_isEquilibrium (h : K.IsEquilibrium c) (C : StateClass) : K.InClass C c :=
  ⟨h.1, fun i => by rw [h.2]; exact C.strains.holds_zero,
    fun p => by rw [h.2]; exact C.chemicals.holds_zero⟩

theorem inClass_nonDeclining_iff : K.InClass .nonDeclining c ↔ K.IsNonDeclining c := by
  simp [InClass, StateClass.nonDeclining, Trend.Holds, CRN.IsNonDeclining, Sum.forall]

theorem inClass_equilibrium_iff : K.InClass .equilibrium c ↔ K.IsEquilibrium c := by
  simp [InClass, StateClass.equilibrium, Trend.Holds, CRN.IsEquilibrium, Sum.forall]

theorem codependent_nonDeclining_iff : K.Codependent .nonDeclining ↔ K.NdsCodependent := by
  simp only [Codependent, NdsCodependent, inClass_nonDeclining_iff]

/-- An all-alive equilibrium and no mixed non-declining state give `C`-co-dependence for
every state class `C`. -/
theorem codependent_of_equilibrium (alive : ∃ c, K.IsEquilibrium c ∧ K.AllAlive c)
    (noMixed : ∀ c, K.IsNonDeclining c → ¬ K.Mixed c) (C : StateClass) : K.Codependent C :=
  ⟨alive.imp fun _ h => ⟨K.inClass_of_isEquilibrium h.1 C, h.2⟩,
    fun c h => noMixed c h.isNonDeclining⟩

end StateClasses

/-! ### Linearity in the strain concentrations -/

section Linearity

variable [Fintype X] [Fintype M] [Fintype ι] [DecidableEq S]

/-- The concentrations of the species of strain `s`. -/
abbrev StrainSpecies (s : S) : Type _ := {i : X // K.strainOf i = s}

/-- The linear contribution of one reaction of strain `s`, for fixed mediator
concentrations `z`. -/
noncomputable def reactionLinear (s : S) (z : M → ℝ) (r : ι) :
    (K.StrainSpecies s → ℝ) →ₗ[ℝ] (X ⊕ M → ℝ) :=
  match K.source r with
  | some i =>
    if h : K.strainOf i = s then
      (LinearMap.proj (R := ℝ) (φ := fun _ : K.StrainSpecies s => ℝ) ⟨i, h⟩).smulRight
        fun x => (K.reaction r).rate * K.chemMonomial z r * (K.reaction r).change x
    else 0
  | none => 0

theorem ownedDrift_elim (s : S) (z : M → ℝ) (y : X → ℝ) :
    K.ownedDrift (Sum.elim y z) s =
      (∑ r, K.reactionLinear s z r) (fun i => y i.1) := by
  funext x
  rw [LinearMap.sum_apply, Finset.sum_apply, ownedDrift]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases hs : K.source r with
  | none => simp [reactionLinear, owner, hs]
  | some i =>
    by_cases hi : K.strainOf i = s
    · simp [reactionLinear, owner, hs, hi, Reaction.flux, K.monomial_of_source hs]
      ring
    · simp [reactionLinear, owner, hs, hi]

/-- For fixed mediator concentrations, the exchange vector of `s` is a linear function
of the concentrations of the species of `s`. -/
theorem exchange_linear (s : S) (z : M → ℝ) :
    ∃ L : (K.StrainSpecies s → ℝ) →ₗ[ℝ] (M → ℝ),
      ∀ y : X → ℝ, (fun p => K.exchange (Sum.elim y z) s p) = L (fun i => y i.1) := by
  refine ⟨LinearMap.pi fun p => (LinearMap.proj (.inr p)).comp (∑ r, K.reactionLinear s z r),
    fun y => ?_⟩
  funext p
  simp [exchange, K.ownedDrift_elim]

/-- For fixed mediator concentrations, the derivatives of the species of `s` are a linear
function of the concentrations of the species of `s`. -/
theorem strainDrift_linear [Fintype S] (s : S) (z : M → ℝ) :
    ∃ L : (K.StrainSpecies s → ℝ) →ₗ[ℝ] (K.StrainSpecies s → ℝ),
      ∀ y : X → ℝ,
        (fun j : K.StrainSpecies s => K.drift (Sum.elim y z) (.inl j.1)) =
          L (fun i => y i.1) := by
  refine ⟨LinearMap.pi fun j => (LinearMap.proj (.inl j.1)).comp
    (∑ r, K.reactionLinear s z r), fun y => ?_⟩
  funext j
  have h := congrFun (K.ownedDrift_elim s z y) (.inl j.1)
  rw [LinearMap.sum_apply, Finset.sum_apply] at h
  simp [K.drift_inl_eq_ownedDrift, j.2, h, Finset.sum_apply]

end Linearity

end Consortium

end CoCulture
