module

public import CoCulture.Library.Consortium

/-!
# Microbial interaction networks

A microbial interaction network (MIN) has strains `S` and mediators `M`. Each strain `s`
has the reproduction reaction `s + A_s → 2 s` and, for each mediator `p`, the production
reaction `s + A_{s,p} → s + p`. A production reaction with rate constant `0` is absent.
Every species `x` decays by `x → ∅` with a positive rate constant. The vectors `A_s` and
`A_{s,p}` have coefficients only on mediators.

`MIN.toConsortium` is the mass-action network of a MIN. Its reproduction, production,
and strain decay reactions belong to their strain; mediator decay reactions are free. The
brief announcement calls a MIN-PS a MIN; a Lean `MIN` is its special case with a single
phenotype per strain and no poisons (`MIN.toMINPS`).
-/

@[expose] public section

open scoped NNReal

namespace CoCulture

/-- A microbial interaction network with strains `S` and mediators `M`. -/
structure MIN (S M : Type*) where
  /-- The mediators `A_s` consumed by the reproduction of `s`. -/
  growthInput : S → M → ℝ≥0
  /-- The rate constant of `s + A_s → 2 s`. -/
  growthRate : S → ℝ≥0
  growthRate_pos : ∀ s, 0 < growthRate s
  /-- The mediators `A_{s,p}` consumed when `s` produces `p`. -/
  outputInput : S → M → M → ℝ≥0
  /-- The rate constant of `s + A_{s,p} → s + p`, or `0` if this reaction is absent. -/
  outputRate : S → M → ℝ≥0
  /-- The rate constant `δ_x` of `x → ∅`. -/
  decay : S ⊕ M → ℝ≥0
  decay_pos : ∀ x, 0 < decay x

namespace MIN

variable {S M : Type*}

/-- The reactions of a MIN. -/
inductive Index (S M : Type*) where
  | grow (s : S)
  | produce (s : S) (p : M)
  | decay (x : S ⊕ M)

/-- The reactions of a MIN, as a sum type. -/
def Index.equiv : Index S M ≃ S ⊕ (S × M) ⊕ (S ⊕ M) where
  toFun
    | .grow s => .inl s
    | .produce s p => .inr (.inl (s, p))
    | .decay x => .inr (.inr x)
  invFun
    | .inl s => .grow s
    | .inr (.inl (s, p)) => .produce s p
    | .inr (.inr x) => .decay x
  left_inv r := by cases r <;> rfl
  right_inv r := by rcases r with s | ⟨s, p⟩ | x <;> rfl

instance [Fintype S] [Fintype M] : Fintype (Index S M) :=
  Fintype.ofEquiv _ Index.equiv.symm

theorem Index.sum_eq [Fintype S] [Fintype M] {β : Type*} [AddCommMonoid β]
    (f : Index S M → β) :
    ∑ r, f r = ∑ s, f (.grow s) + ∑ s, ∑ p, f (.produce s p) + ∑ x, f (.decay x) := by
  rw [← Equiv.sum_comp Index.equiv.symm, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, add_assoc]
  rfl

variable [DecidableEq S] [DecidableEq M]

/-- The mediators `A` as a vector on all species, with coefficient `0` on strains. -/
def chemicals (A : M → ℝ≥0) : S ⊕ M → ℝ≥0 :=
  Sum.elim 0 A

/-- The reactions of a MIN: reproduction, production, and decay. -/
def reaction (N : MIN S M) : Index S M → Reaction (S ⊕ M)
  | .grow s =>
    ⟨Pi.single (.inl s) 1 + chemicals (N.growthInput s), Pi.single (.inl s) 2, N.growthRate s⟩
  | .produce s p =>
    ⟨Pi.single (.inl s) 1 + chemicals (N.outputInput s p),
      Pi.single (.inl s) 1 + Pi.single (.inr p) 1, N.outputRate s p⟩
  | .decay x => ⟨Pi.single x 1, 0, N.decay x⟩

/-- The strain to whose species a reaction applies, if any. -/
def source : Index S M → Option S
  | .grow s | .produce s _ | .decay (.inl s) => some s
  | .decay (.inr _) => none

/-- The mass-action network of a MIN. -/
def toConsortium (N : MIN S M) : Consortium S S M (Index S M) where
  reaction := N.reaction
  strainOf := id
  source := source
  reactant_source r i h := by
    rcases r with s | ⟨s, p⟩ | (s | p) <;> simp_all [source, reaction, chemicals]
  reactant_other r i j h hji := by
    rcases r with s | ⟨s, p⟩ | (s | p) <;> simp_all [source, reaction, chemicals]
  product_source r i j h hp := by
    rcases r with s | ⟨s, p⟩ | (s | p) <;> simp_all [source, reaction, Pi.single_apply]
  reactant_free r h j := by
    rcases r with s | ⟨s, p⟩ | (s | p) <;> simp_all [source, reaction]
  product_free r h j := by
    rcases r with s | ⟨s, p⟩ | (s | p) <;> simp_all [source, reaction]

@[simp] theorem toConsortium_reaction (N : MIN S M) : N.toConsortium.reaction = N.reaction :=
  rfl

@[simp] theorem toConsortium_strainOf (N : MIN S M) : N.toConsortium.strainOf = id :=
  rfl

/-! ### Net changes -/

section Changes

variable (N : MIN S M)

@[simp] theorem change_grow_inl (s j : S) :
    (N.reaction (.grow s)).change (.inl j) = if j = s then 1 else 0 := by
  by_cases h : j = s <;> simp [Reaction.change, reaction, chemicals, h]
  norm_num

@[simp] theorem change_grow_inr (s : S) (p : M) :
    (N.reaction (.grow s)).change (.inr p) = -(N.growthInput s p : ℝ) := by
  simp [Reaction.change, reaction, chemicals]

@[simp] theorem change_produce_inl (s j : S) (q : M) :
    (N.reaction (.produce s q)).change (.inl j) = 0 := by
  simp [Reaction.change, reaction, chemicals, Pi.single_apply]

@[simp] theorem change_produce_inr (s : S) (q p : M) :
    (N.reaction (.produce s q)).change (.inr p) =
      (if p = q then 1 else 0) - (N.outputInput s q p : ℝ) := by
  by_cases h : p = q <;> simp [Reaction.change, reaction, chemicals, h]

@[simp] theorem change_decay (x y : S ⊕ M) :
    (N.reaction (.decay x)).change y = -(if y = x then 1 else 0) := by
  by_cases h : y = x <;> simp [Reaction.change, reaction, h]

end Changes

/-! ### Fluxes -/

variable [Fintype S] [Fintype M] (N : MIN S M)

/-- The monomial `z ^ A` of a vector `A` of mediator coefficients. -/
noncomputable def chemMonomial (A : M → ℝ≥0) (z : M → ℝ) : ℝ :=
  ∏ p, z p ^ (A p : ℝ)

@[simp] theorem flux_grow (c : S ⊕ M → ℝ) (s : S) :
    (N.reaction (.grow s)).flux c =
      N.growthRate s * c (.inl s) * chemMonomial (N.growthInput s) (fun p => c (.inr p)) := by
  have h := N.toConsortium.monomial_of_source (r := .grow s) (i := s) rfl c
  simp only [toConsortium_reaction] at h
  rw [Reaction.flux, h, mul_assoc]
  simp [Consortium.chemMonomial, chemMonomial, reaction, chemicals]

@[simp] theorem flux_produce (c : S ⊕ M → ℝ) (s : S) (p : M) :
    (N.reaction (.produce s p)).flux c =
      N.outputRate s p * c (.inl s) *
        chemMonomial (N.outputInput s p) (fun q => c (.inr q)) := by
  have h := N.toConsortium.monomial_of_source (r := .produce s p) (i := s) rfl c
  simp only [toConsortium_reaction] at h
  rw [Reaction.flux, h, mul_assoc]
  simp [Consortium.chemMonomial, chemMonomial, reaction, chemicals]

@[simp] theorem flux_decay (c : S ⊕ M → ℝ) (x : S ⊕ M) :
    (N.reaction (.decay x)).flux c = N.decay x * c x := by
  simp only [Reaction.flux, reaction, monomial]
  rw [Finset.prod_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-! ### The vector field -/

/-- The derivative of a strain: `ẏ_s = y_s (μ_s z ^ A_s - δ_s)`. -/
theorem drift_strain (c : S ⊕ M → ℝ) (s : S) :
    N.toConsortium.drift c (.inl s) =
      c (.inl s) * (N.growthRate s * chemMonomial (N.growthInput s) (fun p => c (.inr p)) -
        N.decay (.inl s)) := by
  simp only [CRN.drift, toConsortium_reaction]
  rw [Index.sum_eq]
  simp
  ring

/-- The exchange vector of strain `s`: its production minus its consumption of `p`. -/
theorem exchange_eq (c : S ⊕ M → ℝ) (s : S) (p : M) :
    N.toConsortium.exchange c s p =
      c (.inl s) *
        ((∑ q, N.outputRate s q * chemMonomial (N.outputInput s q) (fun x => c (.inr x)) *
            ((if p = q then 1 else 0) - N.outputInput s q p)) -
          N.growthRate s * chemMonomial (N.growthInput s) (fun x => c (.inr x)) *
            N.growthInput s p) := by
  simp only [Consortium.exchange, Consortium.ownedDrift, toConsortium_reaction]
  rw [Index.sum_eq]
  simp [toConsortium, Consortium.owner, source, Fintype.sum_sum_type]
  rw [mul_sub, Finset.mul_sum, neg_add_eq_sub]
  congr 1
  · exact Finset.sum_congr rfl fun q _ => by ring
  · ring

/-- The free reactions of a MIN are the mediator decays. -/
theorem freeDrift_chemical (c : S ⊕ M → ℝ) (p : M) :
    N.toConsortium.freeDrift c (.inr p) = -(N.decay (.inr p) * c (.inr p)) := by
  simp only [Consortium.freeDrift, toConsortium_reaction]
  rw [Index.sum_eq]
  simp [toConsortium, source, Fintype.sum_sum_type]

/-- `ż_p = ∑ s, (e_s(c))_p - δ_p z_p`. -/
theorem drift_chemical (c : S ⊕ M → ℝ) (p : M) :
    N.toConsortium.drift c (.inr p) =
      ∑ s, N.toConsortium.exchange c s p - N.decay (.inr p) * c (.inr p) := by
  rw [N.toConsortium.drift_eq_ownedDrift_add_freeDrift, freeDrift_chemical]
  simp [Consortium.exchange, sub_eq_add_neg]

/-- The free reactions of a MIN, the decays of the mediators, deplete every present
mediator. -/
theorem freeDepletion : N.toConsortium.FreeDepletion := by
  intro c hc p h
  rw [N.freeDrift_chemical] at h
  have hδ : (0 : ℝ) < N.decay (.inr p) := by exact_mod_cast N.decay_pos (.inr p)
  by_contra hp
  linarith [mul_pos hδ (lt_of_le_of_ne (hc _) (Ne.symm hp))]

end MIN

end CoCulture
