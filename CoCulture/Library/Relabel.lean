module

public import CoCulture.Library.Consortium

/-!
# Relabeling species and adding absent reactions

Two networks have the same vector field if a bijection of species and an injection of
reactions identify their reactions, and every other reaction has rate constant `0`
(`CRN.drift_embed`). For two consortia with the same strains and mediators, a bijection of
strain species that keeps the strain of every species and the vector field also keeps the
state classes, the all-alive and mixed configurations, and co-dependence.
-/

@[expose] public section

namespace CoCulture

namespace CRN

variable {σ τ ι κ : Type*} [Fintype σ] [Fintype τ] [Fintype ι] [Fintype κ]

/-- Relabeling the species and the reactions, and adding reactions with rate constant `0`,
keeps the vector field. -/
theorem drift_embed (N : CRN σ ι) (N' : CRN τ κ) (e : σ ≃ τ) (f : ι → κ)
    (hf : Function.Injective f)
    (hreactant : ∀ r x, (N'.reaction (f r)).reactant (e x) = (N.reaction r).reactant x)
    (hproduct : ∀ r x, (N'.reaction (f r)).product (e x) = (N.reaction r).product x)
    (hrate : ∀ r, (N'.reaction (f r)).rate = (N.reaction r).rate)
    (hzero : ∀ k, (∀ r, f r ≠ k) → (N'.reaction k).rate = 0) (c : σ → ℝ) (x : σ) :
    N'.drift (c ∘ e.symm) (e x) = N.drift c x := by
  have flux (r : ι) : (N'.reaction (f r)).flux (c ∘ e.symm) = (N.reaction r).flux c := by
    simp only [Reaction.flux, monomial, hrate]
    congr 1
    rw [← e.prod_comp]
    simp [hreactant]
  have change (r : ι) : (N'.reaction (f r)).change (e x) = (N.reaction r).change x := by
    simp [Reaction.change, hreactant, hproduct]
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun k hk => ?_) fun r => by rw [flux, change]
  simp [Reaction.flux, hzero k fun r h => hk ⟨r, h⟩]

end CRN

namespace Consortium

variable {S X X' M ι ι' : Type*}

/-- The bijection of species induced by a bijection `e` of strain species. -/
def speciesEquiv (M : Type*) (e : X ≃ X') : X ⊕ M ≃ X' ⊕ M :=
  Equiv.sumCongr e (Equiv.refl M)

@[simp] theorem speciesEquiv_inl (e : X ≃ X') (i : X) :
    speciesEquiv M e (.inl i) = .inl (e i) :=
  rfl

@[simp] theorem speciesEquiv_inr (e : X ≃ X') (p : M) :
    speciesEquiv M e (.inr p) = .inr p :=
  rfl

@[simp] theorem speciesEquiv_symm_inl (e : X ≃ X') (i : X') :
    (speciesEquiv M e).symm (.inl i) = .inl (e.symm i) :=
  rfl

@[simp] theorem speciesEquiv_symm_inr (e : X ≃ X') (p : M) :
    (speciesEquiv M e).symm (.inr p) = .inr p :=
  rfl

theorem comp_speciesEquiv_symm (e : X ≃ X') (c' : X' ⊕ M → ℝ) :
    (c' ∘ speciesEquiv M e) ∘ (speciesEquiv M e).symm = c' :=
  funext fun x => by simp

variable [Fintype X] [Fintype X'] [Fintype M] [Fintype ι] [Fintype ι']

/-- `K'` is `K` with strain species relabeled by `e`: the bijection keeps the strain of
every strain species and the vector field. -/
structure Relabeling (K : Consortium S X M ι) (K' : Consortium S X' M ι') (e : X ≃ X') :
    Prop where
  strainOf_eq : ∀ i, K'.strainOf (e i) = K.strainOf i
  drift_eq : ∀ c x, K'.drift (c ∘ (speciesEquiv M e).symm) (speciesEquiv M e x) = K.drift c x

namespace Relabeling

variable {K : Consortium S X M ι} {K' : Consortium S X' M ι'} {e : X ≃ X'}
  (h : Relabeling K K' e)
include h

theorem inClass_iff (C : StateClass) (c : X ⊕ M → ℝ) :
    K'.InClass C (c ∘ (speciesEquiv M e).symm) ↔ K.InClass C c := by
  refine and_congr ⟨fun hc x => by simpa using hc (speciesEquiv M e x), fun hc _ => hc _⟩
    (and_congr ⟨fun hc i => ?_, fun hc i' => ?_⟩ ⟨fun hc p => ?_, fun hc p => ?_⟩)
  · simpa [← h.drift_eq] using hc (e i)
  · obtain ⟨i, rfl⟩ := e.surjective i'
    simpa [← h.drift_eq] using hc i
  · simpa [← h.drift_eq] using hc p
  · simpa [← h.drift_eq] using hc p

theorem present_iff (c : X ⊕ M → ℝ) (s : S) :
    K'.Present (c ∘ (speciesEquiv M e).symm) s ↔ K.Present c s := by
  constructor
  · rintro ⟨i', hs, hpos⟩
    obtain ⟨i, rfl⟩ := e.surjective i'
    exact ⟨i, by rw [← h.strainOf_eq]; exact hs, by simpa using hpos⟩
  · rintro ⟨i, hs, hpos⟩
    exact ⟨e i, by rw [h.strainOf_eq]; exact hs, by simpa using hpos⟩

theorem allAlive_iff (c : X ⊕ M → ℝ) :
    K'.AllAlive (c ∘ (speciesEquiv M e).symm) ↔ K.AllAlive c := by
  simp only [AllAlive, h.present_iff]

theorem mixed_iff (c : X ⊕ M → ℝ) :
    K'.Mixed (c ∘ (speciesEquiv M e).symm) ↔ K.Mixed c := by
  simp only [Mixed, AllAlive, AllDead, h.present_iff]

theorem exists_allAlive_iff (C : StateClass) :
    (∃ c', K'.InClass C c' ∧ K'.AllAlive c') ↔ ∃ c, K.InClass C c ∧ K.AllAlive c := by
  constructor
  · rintro ⟨c', hc, alive⟩
    rw [← comp_speciesEquiv_symm e c', h.inClass_iff] at hc
    rw [← comp_speciesEquiv_symm e c', h.allAlive_iff] at alive
    exact ⟨_, hc, alive⟩
  · rintro ⟨c, hc, alive⟩
    exact ⟨_, (h.inClass_iff C c).mpr hc, (h.allAlive_iff c).mpr alive⟩

theorem forall_not_mixed_iff (C : StateClass) :
    (∀ c', K'.InClass C c' → ¬ K'.Mixed c') ↔ ∀ c, K.InClass C c → ¬ K.Mixed c := by
  constructor
  · intro hK c hc
    rw [← h.mixed_iff]
    exact hK _ ((h.inClass_iff C c).mpr hc)
  · intro hK c' hc
    rw [← comp_speciesEquiv_symm e c', h.inClass_iff] at hc
    rw [← comp_speciesEquiv_symm e c', h.mixed_iff]
    exact hK _ hc

theorem codependent_iff (C : StateClass) : K'.Codependent C ↔ K.Codependent C :=
  and_congr (h.exists_allAlive_iff C) (h.forall_not_mixed_iff C)

end Relabeling

end Consortium

end CoCulture
