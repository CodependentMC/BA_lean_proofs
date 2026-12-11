module

public import CoCulture.Library.Bounds

/-!
# Microbial interaction networks with phenotype switching

In a MIN-PS, each strain `s` has a nonempty finite set `H s` of phenotypes, and some
mediators are poisons. A phenotype `i` has the reproduction reaction `i + A_i → 2 i`, where
/- `A_i` contains no poison -/ production reactions `i + A_{i,p} → i + p`, switching reactions
`i + q → j` to other phenotypes `j` of the same strain upon a signal `q`, and poisoning
reactions `i + x → ∅` by poisons `x`. The vectors `A_i` and `A_{i,p}` have coefficients in
`ℝ≥0` on the mediators. Every species decays with a positive rate constant. Reactions with
rate constant `0` are absent. The brief announcement calls a MIN-PS a MIN.

`MINPS.toConsortium` is the mass-action network of a MIN-PS. Every reaction except the
decay of a mediator belongs to the strain of its phenotype.
-/

@[expose] public section

open scoped NNReal

namespace CoCulture

/-- A microbial interaction network with phenotype switching, with strains `S`,
phenotypes `H s` of each strain `s`, and mediators `M`. -/
structure MINPS (S : Type*) (H : S → Type*) (M : Type*) where
  /-- The poisons `P ⊆ M`. -/
  poisons : Finset M
  /-- The mediators `A_i` consumed by the reproduction of phenotype `i`. -/
  growthInput : (Σ s, H s) → M → ℝ≥0
  -- growthInput_not_poison : ∀ i q, growthInput i q ≠ 0 → q ∉ poisons -- moved to BINRB.noDualRole
  /-- The rate constant of `i + A_i → 2 i`. -/
  growthRate : (Σ s, H s) → ℝ≥0
  growthRate_pos : ∀ i, 0 < growthRate i
  /-- The mediators `A_{i,p}` consumed when `i` produces `p`. -/
  outputInput : (Σ s, H s) → M → M → ℝ≥0
  /-- The rate constant of `i + A_{i,p} → i + p`, or `0`. -/
  outputRate : (Σ s, H s) → M → ℝ≥0
  /-- The rate constant of the switch `i + q → j` within strain `s`, or `0`. -/
  switchRate : (s : S) → H s → H s → M → ℝ≥0
  switchRate_self : ∀ s i q, switchRate s i i q = 0
  /-- The rate constant of `i + x → ∅`, or `0`. -/
  poisonRate : (Σ s, H s) → M → ℝ≥0
  poisonRate_poison : ∀ i x, poisonRate i x ≠ 0 → x ∈ poisons
  /-- The rate constant `δ_x` of `x → ∅`. -/
  decay : (Σ s, H s) ⊕ M → ℝ≥0
  decay_pos : ∀ x, 0 < decay x
  phenotypes_nonempty : ∀ s, Nonempty (H s)

namespace MINPS

variable {S : Type*} {H : S → Type*} {M : Type*}

/-- The reactions of a MIN-PS. -/
inductive Index (S : Type*) (H : S → Type*) (M : Type*) where
  | grow (i : Σ s, H s)
  | produce (i : Σ s, H s) (p : M)
  | switch (s : S) (i j : H s) (q : M)
  | poison (i : Σ s, H s) (x : M)
  | decay (x : (Σ s, H s) ⊕ M)

/-- The reactions of a MIN-PS, as a sum type. -/
def Index.equiv : Index S H M ≃
    (Σ s, H s) ⊕ ((Σ s, H s) × M) ⊕ (Σ s, H s × H s × M) ⊕ ((Σ s, H s) × M) ⊕
      ((Σ s, H s) ⊕ M) where
  toFun
    | .grow i => .inl i
    | .produce i p => .inr (.inl (i, p))
    | .switch s i j q => .inr (.inr (.inl ⟨s, i, j, q⟩))
    | .poison i x => .inr (.inr (.inr (.inl (i, x))))
    | .decay x => .inr (.inr (.inr (.inr x)))
  invFun
    | .inl i => .grow i
    | .inr (.inl (i, p)) => .produce i p
    | .inr (.inr (.inl ⟨s, i, j, q⟩)) => .switch s i j q
    | .inr (.inr (.inr (.inl (i, x)))) => .poison i x
    | .inr (.inr (.inr (.inr x))) => .decay x
  left_inv r := by cases r <;> rfl
  right_inv r := by rcases r with i | ⟨i, p⟩ | ⟨s, i, j, q⟩ | ⟨i, x⟩ | x <;> rfl

instance [Fintype S] [∀ s, Fintype (H s)] [Fintype M] : Fintype (Index S H M) :=
  Fintype.ofEquiv _ Index.equiv.symm

theorem Index.sum_eq [Fintype S] [∀ s, Fintype (H s)] [Fintype M] {β : Type*}
    [AddCommMonoid β] (f : Index S H M → β) :
    ∑ r, f r = ∑ i, f (.grow i) + ∑ i, ∑ p, f (.produce i p) +
      ∑ s, ∑ i, ∑ j, ∑ q, f (.switch s i j q) + ∑ i, ∑ x, f (.poison i x) +
        ∑ x, f (.decay x) := by
  rw [← Equiv.sum_comp Index.equiv.symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma, add_assoc]
  rfl

variable [DecidableEq S] [∀ s, DecidableEq (H s)] [DecidableEq M]

/-- The mediators `A` as a vector on all species, with coefficient `0` on phenotypes. -/
def chemicals (A : M → ℝ≥0) : (Σ s, H s) ⊕ M → ℝ≥0 :=
  Sum.elim 0 A

/-- The reactions of a MIN-PS: reproduction, production, switching, poisoning, decay. -/
def reaction (N : MINPS S H M) : Index S H M → Reaction ((Σ s, H s) ⊕ M)
  | .grow i =>
    ⟨Pi.single (.inl i) 1 + chemicals (N.growthInput i), Pi.single (.inl i) 2, N.growthRate i⟩
  | .produce i p =>
    ⟨Pi.single (.inl i) 1 + chemicals (N.outputInput i p),
      Pi.single (.inl i) 1 + Pi.single (.inr p) 1, N.outputRate i p⟩
  | .switch s i j q =>
    ⟨Pi.single (.inl ⟨s, i⟩) 1 + Pi.single (.inr q) 1, Pi.single (.inl ⟨s, j⟩) 1,
      N.switchRate s i j q⟩
  | .poison i x => ⟨Pi.single (.inl i) 1 + Pi.single (.inr x) 1, 0, N.poisonRate i x⟩
  | .decay x => ⟨Pi.single x 1, 0, N.decay x⟩

/-- The phenotype to which a reaction applies, if any. -/
def source : Index S H M → Option (Σ s, H s)
  | .grow i | .produce i _ | .poison i _ | .decay (.inl i) => some i
  | .switch s i _ _ => some ⟨s, i⟩
  | .decay (.inr _) => none

/-- The mass-action network of a MIN-PS. -/
def toConsortium (N : MINPS S H M) : Consortium S (Σ s, H s) M (Index S H M) where
  reaction := N.reaction
  strainOf := Sigma.fst
  source := source
  reactant_source r i h := by
    rcases r with i | ⟨i, p⟩ | ⟨s, i, j, q⟩ | ⟨i, x⟩ | (i | p) <;>
      simp_all [source, reaction, chemicals]
  reactant_other r i j h hji := by
    rcases r with i | ⟨i, p⟩ | ⟨s, i, j, q⟩ | ⟨i, x⟩ | (i | p) <;>
      simp_all [source, reaction, chemicals]
  product_source r i j h hp := by
    rcases r with i | ⟨i, p⟩ | ⟨s, i, j, q⟩ | ⟨i, x⟩ | (i | p) <;>
      simp_all [source, reaction, Pi.single_apply]
    subst_vars; rfl
  reactant_free r h j := by
    rcases r with i | ⟨i, p⟩ | ⟨s, i, j, q⟩ | ⟨i, x⟩ | (i | p) <;> simp_all [source, reaction]
  product_free r h j := by
    rcases r with i | ⟨i, p⟩ | ⟨s, i, j, q⟩ | ⟨i, x⟩ | (i | p) <;> simp_all [source, reaction]

@[simp] theorem toConsortium_reaction (N : MINPS S H M) : N.toConsortium.reaction = N.reaction :=
  rfl

@[simp] theorem toConsortium_strainOf (N : MINPS S H M) :
    N.toConsortium.strainOf = Sigma.fst :=
  rfl

/-! ### Net changes -/

section Changes

variable (N : MINPS S H M)

@[simp] theorem change_grow_inl (i j : Σ s, H s) :
    (N.reaction (.grow i)).change (.inl j) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [Reaction.change, reaction, chemicals, h]
  norm_num

@[simp] theorem change_grow_inr (i : Σ s, H s) (p : M) :
    (N.reaction (.grow i)).change (.inr p) = -(N.growthInput i p : ℝ) := by
  simp [Reaction.change, reaction, chemicals]

@[simp] theorem change_produce_inl (i j : Σ s, H s) (q : M) :
    (N.reaction (.produce i q)).change (.inl j) = 0 := by
  simp [Reaction.change, reaction, chemicals, Pi.single_apply]

@[simp] theorem change_produce_inr (i : Σ s, H s) (q p : M) :
    (N.reaction (.produce i q)).change (.inr p) =
      (if p = q then 1 else 0) - (N.outputInput i q p : ℝ) := by
  simp only [Reaction.change, reaction, chemicals]
  split_ifs <;> simp_all

@[simp] theorem change_switch_inl (s : S) (i j : H s) (q : M) (k : Σ s, H s) :
    (N.reaction (.switch s i j q)).change (.inl k) =
      (if k = ⟨s, j⟩ then 1 else 0) - (if k = ⟨s, i⟩ then 1 else 0) := by
  simp only [Reaction.change, reaction]
  split_ifs <;> simp_all

@[simp] theorem change_switch_inr (s : S) (i j : H s) (q p : M) :
    (N.reaction (.switch s i j q)).change (.inr p) = -(if p = q then 1 else 0) := by
  by_cases h : p = q <;> simp [Reaction.change, reaction, h]

@[simp] theorem change_poison_inl (i k : Σ s, H s) (x : M) :
    (N.reaction (.poison i x)).change (.inl k) = -(if k = i then 1 else 0) := by
  by_cases h : k = i <;> simp [Reaction.change, reaction, h]

@[simp] theorem change_poison_inr (i : Σ s, H s) (x p : M) :
    (N.reaction (.poison i x)).change (.inr p) = -(if p = x then 1 else 0) := by
  by_cases h : p = x <;> simp [Reaction.change, reaction, h]

@[simp] theorem change_decay (x y : (Σ s, H s) ⊕ M) :
    (N.reaction (.decay x)).change y = -(if y = x then 1 else 0) := by
  by_cases h : y = x <;> simp [Reaction.change, reaction, h]

end Changes

variable [Fintype S] [∀ s, Fintype (H s)] [Fintype M] (N : MINPS S H M)

/-- The monomial `z ^ A` of a vector `A` of mediator coefficients. -/
noncomputable def chemMonomial (A : M → ℝ≥0) (z : M → ℝ) : ℝ :=
  ∏ p, z p ^ (A p : ℝ)

@[simp] theorem flux_grow (c : (Σ s, H s) ⊕ M → ℝ) (i : Σ s, H s) :
    (N.reaction (.grow i)).flux c =
      N.growthRate i * c (.inl i) * chemMonomial (N.growthInput i) (fun p => c (.inr p)) := by
  have h := N.toConsortium.monomial_of_source (r := .grow i) (i := i) rfl c
  simp only [toConsortium_reaction] at h
  rw [Reaction.flux, h, mul_assoc]
  simp [Consortium.chemMonomial, chemMonomial, reaction, chemicals]

@[simp] theorem flux_produce (c : (Σ s, H s) ⊕ M → ℝ) (i : Σ s, H s) (p : M) :
    (N.reaction (.produce i p)).flux c =
      N.outputRate i p * c (.inl i) *
        chemMonomial (N.outputInput i p) (fun q => c (.inr q)) := by
  have h := N.toConsortium.monomial_of_source (r := .produce i p) (i := i) rfl c
  simp only [toConsortium_reaction] at h
  rw [Reaction.flux, h, mul_assoc]
  simp [Consortium.chemMonomial, chemMonomial, reaction, chemicals]

@[simp] theorem flux_decay (c : (Σ s, H s) ⊕ M → ℝ) (x : (Σ s, H s) ⊕ M) :
    (N.reaction (.decay x)).flux c = N.decay x * c x := by
  simp only [Reaction.flux, reaction, monomial]
  rw [Finset.prod_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- The free reactions of a MIN-PS are the mediator decays. -/
theorem freeDrift_chemical (c : (Σ s, H s) ⊕ M → ℝ) (p : M) :
    N.toConsortium.freeDrift c (.inr p) = -(N.decay (.inr p) * c (.inr p)) := by
  simp only [Consortium.freeDrift, toConsortium_reaction]
  rw [Index.sum_eq]
  simp [toConsortium, source, Fintype.sum_sum_type]

/-- `ż_p = ∑ s, (e_s(c))_p - δ_p z_p`. -/
theorem drift_chemical (c : (Σ s, H s) ⊕ M → ℝ) (p : M) :
    N.toConsortium.drift c (.inr p) =
      ∑ s, N.toConsortium.exchange c s p - N.decay (.inr p) * c (.inr p) := by
  rw [N.toConsortium.drift_eq_ownedDrift_add_freeDrift, freeDrift_chemical]
  simp [Consortium.exchange, sub_eq_add_neg]

/-- The free reactions of a MIN-PS, the decays of the mediators, deplete every present
mediator. -/
theorem freeDepletion : N.toConsortium.FreeDepletion := by
  intro c hc p h
  rw [N.freeDrift_chemical] at h
  have hδ : (0 : ℝ) < N.decay (.inr p) := by exact_mod_cast N.decay_pos (.inr p)
  by_contra hp
  linarith [mul_pos hδ (lt_of_le_of_ne (hc _) (Ne.symm hp))]

/-- If no equilibrium is mixed, every all-alive equilibrium has independent strain
exchange vectors, so there are at least as many mediators as strains. -/
theorem mediatorBound_of_equilibrium (hn : 2 ≤ Fintype.card S) {c : (Σ s, H s) ⊕ M → ℝ}
    (hc : N.toConsortium.IsEquilibrium c) (alive : N.toConsortium.AllAlive c)
    (noMixed : ∀ c', N.toConsortium.IsEquilibrium c' → ¬ N.toConsortium.Mixed c') :
    LinearIndependent ℝ (N.toConsortium.exchange c) ∧ Fintype.card S ≤ Fintype.card M := by
  have hclass := N.toConsortium.inClass_equilibrium_iff.mpr hc
  have hdep : N.toConsortium.Codependent .equilibrium :=
    ⟨⟨c, hclass, alive⟩, fun c' h => noMixed c' (N.toConsortium.inClass_equilibrium_iff.mp h)⟩
  have ind := N.toConsortium.linearIndependent_exchange hn hdep N.freeDepletion hclass alive
  exact ⟨ind, by simpa using ind.fintype_card_le_finrank⟩

/-- If no state with all derivatives nonnegative is mixed, every all-alive state with
that property has independent strain exchange vectors and satisfies the mediator bound. -/
theorem mediatorBound_of_nonDeclining (hn : 2 ≤ Fintype.card S) {c : (Σ s, H s) ⊕ M → ℝ}
    (hc : N.toConsortium.IsNonDeclining c) (alive : N.toConsortium.AllAlive c)
    (noMixed : ∀ c', N.toConsortium.IsNonDeclining c' → ¬ N.toConsortium.Mixed c') :
    LinearIndependent ℝ (N.toConsortium.exchange c) ∧ Fintype.card S ≤ Fintype.card M := by
  have hclass := N.toConsortium.inClass_nonDeclining_iff.mpr hc
  have hdep := N.toConsortium.codependent_nonDeclining_iff.mpr ⟨⟨c, hc, alive⟩, noMixed⟩
  have ind := N.toConsortium.linearIndependent_exchange hn hdep N.freeDepletion hclass alive
  exact ⟨ind, by simpa using ind.fintype_card_le_finrank⟩

end MINPS

end CoCulture
