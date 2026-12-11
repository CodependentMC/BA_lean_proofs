module

public import CoCulture.Models.SinglePhenotype

/-!
# The model

Brief announcement, Section 2 (Model).

## Paper statement

A CRN consists of a finite set $\mathcal S$ of species and a finite set of reactions. A
reaction $r$ turns its reactant complex $a_r\in\mathbb R_{\ge0}^{\mathcal S}$ into its
product complex $b_r\in\mathbb R_{\ge0}^{\mathcal S}$ and has a rate constant $k_r>0$. A
configuration $c\in\mathbb R_{\ge0}^{\mathcal S}$ evolves according to
$\dot c=\sum_r k_r\,c^{a_r}\,(b_r-a_r)$, where $c^{a}=\prod_{x}c_x^{a_x}$ and $0^0=1$.

A MIN has strains $S$, mediators $M$ with poisons $P\subseteq M$, and phenotypes $H_s$ for
each strain $s$; its species are $H\sqcup M$. A phenotype $i\in H_s$ has a unique
reproduction reaction $i+A_i\to2i$ and production reactions $i+A_{i,p}\to i+p$, where
$A_i\in\mathbb R_{\ge0}^{M\setminus P}$ and $A_{i,p}\in\mathbb R_{\ge0}^M$, switching
reactions $i+q\to j$ for $j\in H_s\setminus\{i\}$, and poisoning reactions
$i+x\to\emptyset$ for $x\in P$. Every species $x$ decays by $x\to\emptyset$ with rate
constant $\delta_x>0$. We identify a strain that has a single phenotype with this
phenotype.

Strain $s$ is present in $c$ if $y_s\neq0$. The exchange vector of $s$ is
$e_s(c)=\sum_{r\text{ belongs to }s}k_r\,c^{a_r}\,(b_r-a_r)|_M$. A configuration
$c=(y,z)$ is quasi-steady if $\dot y\ge0$ and $\dot z=0$. A configuration is mixed if
some strain is present and some strain is absent. A network is co-dependent if it has an
all-alive quasi-steady state and none of its quasi-steady states is mixed.

## Reading the Lean statements

Rate constants are in `ℝ≥0`. Positivity is required where the paper requires it: for
reproduction and decay. A production, switching, or poisoning reaction with rate constant
`0` contributes nothing to the dynamics; this models an absent reaction. Configurations are
functions to `ℝ`, and quasi-steady states and equilibria require nonnegativity
explicitly. Equilibria, which Section 3 uses, are `IsEquilibrium`, and they form the state
class `StateClass.equilibrium` (`inClass_equilibrium_iff`).

The MIN of the paper is the Lean `MINPS`, whose name refers to phenotype switching. A MIN
in which every strain has a single phenotype and there are no poisons is also available as
a Lean `MIN`, with species `S ⊕ M`. `MIN.toMINPS` identifies it with a `MINPS` whose
phenotypes are `⟨s, ()⟩` (`singlePhenotype_eq`). The vector fields agree up to this
relabeling (`singlePhenotype_drift`), and so does co-dependence
(`singlePhenotype_codependent_iff`). The examples use this identification.

Quasi-steady states form a Lean state class: a pair of constraints
`Trend.nondecreasing` ($\ge0$) or `Trend.constant` ($=0$), one for the strain species and
one for the mediators. `InClass C c` states that `c` is nonnegative and satisfies the
constraints of `C`, and the quasi-steady states are `InClass StateClass.quasiSteady`. The
library defines co-dependence for every state class, and the co-dependence of the paper is
`Codependent StateClass.quasiSteady`. See the
[proof locations](PROOFS.md#the-model) for the definitions.
-/

@[expose] public section

open scoped NNReal

namespace CoCulture.Paper.Model

/-- The mass-action vector field of a CRN. -/
theorem drift_eq {σ ι : Type*} [Fintype σ] [Fintype ι] (N : CRN σ ι) (c : σ → ℝ) (x : σ) :
    N.drift c x =
      ∑ r, ((N.reaction r).rate : ℝ) * (∏ y, c y ^ ((N.reaction r).reactant y : ℝ)) *
        (((N.reaction r).product x : ℝ) - (N.reaction r).reactant x) :=
  rfl

/-- The reactions of a MIN. -/
theorem reaction_eq {S : Type*} {H : S → Type*} {M : Type*} [DecidableEq S]
    [∀ s, DecidableEq (H s)] [DecidableEq M] (N : MINPS S H M) (i : Σ s, H s) (s : S)
    (a b : H s) (p : M) (x : (Σ s, H s) ⊕ M) :
    N.reaction (.grow i) = ⟨Pi.single (.inl i) 1 + MINPS.chemicals (N.growthInput i),
        Pi.single (.inl i) 2, N.growthRate i⟩ ∧
      N.reaction (.produce i p) = ⟨Pi.single (.inl i) 1 + MINPS.chemicals (N.outputInput i p),
        Pi.single (.inl i) 1 + Pi.single (.inr p) 1, N.outputRate i p⟩ ∧
      N.reaction (.switch s a b p) = ⟨Pi.single (.inl ⟨s, a⟩) 1 + Pi.single (.inr p) 1,
        Pi.single (.inl ⟨s, b⟩) 1, N.switchRate s a b p⟩ ∧
      N.reaction (.poison i p) = ⟨Pi.single (.inl i) 1 + Pi.single (.inr p) 1, 0,
        N.poisonRate i p⟩ ∧
      N.reaction (.decay x) = ⟨Pi.single x 1, 0, N.decay x⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

section SinglePhenotype

variable {S M : Type*}

/-- A MIN with a single phenotype per strain and no poisons: the phenotype `⟨s, ()⟩` of
strain `s` has the reactions of `s` in the Lean `MIN` `N`, and no switching or poisoning
reaction is present. -/
theorem singlePhenotype_eq (N : MIN S M) :
    N.toMINPS.poisons = ∅ ∧ (∀ i, N.toMINPS.growthInput i = N.growthInput i.1) ∧
      (∀ i, N.toMINPS.growthRate i = N.growthRate i.1) ∧
      (∀ i, N.toMINPS.outputInput i = N.outputInput i.1) ∧
      (∀ i, N.toMINPS.outputRate i = N.outputRate i.1) ∧
      (∀ s i j q, N.toMINPS.switchRate s i j q = 0) ∧ (∀ i x, N.toMINPS.poisonRate i x = 0) ∧
      (∀ s, N.toMINPS.decay (.inl ⟨s, ()⟩) = N.decay (.inl s)) ∧
      ∀ p, N.toMINPS.decay (.inr p) = N.decay (.inr p) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable [DecidableEq S] [DecidableEq M] [Fintype S] [Fintype M]

/-- The vector field of `N.toMINPS` is that of `N`, up to relabeling `s` as `⟨s, ()⟩`. -/
theorem singlePhenotype_drift (N : MIN S M) (c : S ⊕ M → ℝ) (x : S ⊕ M) :
    N.toMINPS.toConsortium.drift (c ∘ (Consortium.speciesEquiv M (MIN.phenotypeEquiv S)).symm)
        (Consortium.speciesEquiv M (MIN.phenotypeEquiv S) x) =
      N.toConsortium.drift c x :=
  N.drift_toMINPS c x

/-- `N.toMINPS` and `N` are `C`-co-dependent for the same state classes `C`. -/
theorem singlePhenotype_codependent_iff (N : MIN S M) (C : StateClass) :
    N.toMINPS.toConsortium.Codependent C ↔ N.toConsortium.Codependent C :=
  N.codependent_toMINPS_iff C

end SinglePhenotype

/-- A configuration is an equilibrium if it is nonnegative and every derivative vanishes. -/
theorem isEquilibrium_iff {σ ι : Type*} [Fintype σ] [Fintype ι] (N : CRN σ ι)
    (c : σ → ℝ) : N.IsEquilibrium c ↔ (∀ x, 0 ≤ c x) ∧ ∀ x, N.drift c x = 0 :=
  Iff.rfl

/-- The constraints of a state class: nonnegative or zero derivatives. -/
theorem trend_holds_iff (v : ℝ) :
    (Trend.nondecreasing.Holds v ↔ 0 ≤ v) ∧ (Trend.constant.Holds v ↔ v = 0) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The state classes of non-declining states, equilibria, and quasi-steady states. -/
theorem stateClass_eq :
    StateClass.nonDeclining = ⟨.nondecreasing, .nondecreasing⟩ ∧
      StateClass.equilibrium = ⟨.constant, .constant⟩ ∧
      StateClass.quasiSteady = ⟨.nondecreasing, .constant⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- A configuration is in the state class `C` if it is nonnegative and the derivatives of its
strain species and of its mediators satisfy the constraints of `C`. -/
theorem inClass_iff {S X M ι : Type*} [Fintype X] [Fintype M] [Fintype ι]
    (K : Consortium S X M ι) (C : StateClass) (c : X ⊕ M → ℝ) :
    K.InClass C c ↔ (∀ x, 0 ≤ c x) ∧ (∀ i, C.strains.Holds (K.drift c (.inl i))) ∧
      ∀ p, C.chemicals.Holds (K.drift c (.inr p)) :=
  Iff.rfl

/-- A configuration is quasi-steady if it is nonnegative, no strain species declines, and
no mediator changes. -/
theorem inClass_quasiSteady_iff {S X M ι : Type*} [Fintype X] [Fintype M] [Fintype ι]
    (K : Consortium S X M ι) (c : X ⊕ M → ℝ) :
    K.InClass .quasiSteady c ↔
      (∀ x, 0 ≤ c x) ∧ (∀ i, 0 ≤ K.drift c (.inl i)) ∧ ∀ p, K.drift c (.inr p) = 0 :=
  Iff.rfl

/-- The states of the class `equilibrium` are the equilibria. -/
theorem inClass_equilibrium_iff {S X M ι : Type*} [Fintype X] [Fintype M] [Fintype ι]
    (K : Consortium S X M ι) (c : X ⊕ M → ℝ) :
    K.InClass .equilibrium c ↔ K.IsEquilibrium c :=
  K.inClass_equilibrium_iff

/-- A strain is present if one of its species has positive concentration. -/
theorem present_iff {S X M ι : Type*} (K : Consortium S X M ι) (c : X ⊕ M → ℝ) (s : S) :
    K.Present c s ↔ ∃ i, K.strainOf i = s ∧ 0 < c (.inl i) :=
  Iff.rfl

/-- A configuration is mixed if it is neither all-alive nor all-dead. -/
theorem mixed_iff {S X M ι : Type*} (K : Consortium S X M ι) (c : X ⊕ M → ℝ) :
    K.Mixed c ↔ ¬ (∀ s, K.Present c s) ∧ ¬ (∀ s, ¬ K.Present c s) :=
  Iff.rfl

/-- Co-dependence: an all-alive quasi-steady state exists, and no quasi-steady state is
mixed. -/
theorem codependent_iff {S X M ι : Type*} [Fintype X] [Fintype M] [Fintype ι]
    (K : Consortium S X M ι) :
    K.Codependent .quasiSteady ↔
      (∃ c, K.InClass .quasiSteady c ∧ K.AllAlive c) ∧
        ∀ c, K.InClass .quasiSteady c → ¬ K.Mixed c :=
  Iff.rfl

/-- The exchange vector sums the effects of the reactions belonging to a strain. -/
theorem exchange_eq {S X M ι : Type*} [Fintype X] [Fintype M] [Fintype ι] [DecidableEq S]
    (K : Consortium S X M ι) (c : X ⊕ M → ℝ) (s : S) (p : M) :
    K.exchange c s p =
      ∑ r, if K.owner r = some s then
        (K.reaction r).flux c * (K.reaction r).change (.inr p) else 0 :=
  rfl

end CoCulture.Paper.Model
