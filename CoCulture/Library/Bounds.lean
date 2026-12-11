module

public import CoCulture.Library.Consortium
public import CoCulture.Library.Kernel

/-!
# The lower bound on the number of mediators

Fix a state class `C` and an all-alive state `c` in `C`. Rescaling the strains of `c` by
nonnegative weights `w` keeps all mediators, multiplies every strain derivative by its
weight, and changes every mediator derivative by `∑ s, (w s - 1) * e_s(c)`. If `w - 1` is
orthogonal to the exchange vectors, the rescaled configuration is again in `C`. If `w` also
has a zero and a positive entry, it is mixed.

In a `C`-co-dependent consortium, every vector orthogonal to the exchange vectors is
therefore constant. If the exchange vectors summed to zero, the mediators would follow the
free reactions alone. When these deplete the mediators, all mediators would be absent, all
exchange vectors nonnegative and hence zero, and every vector orthogonal to them. With at
least two strains, some such vector is not constant. Hence the exchange vectors are
linearly independent, and there are at least as many mediators as strains.

The first part does not use the free reactions. With more than `m + 1` strains, some
nonzero vector with zero sum is orthogonal to the exchange vectors. Being constant, it
vanishes. Hence every `C`-co-dependent consortium has `n ≤ m + 1`, even with an external
supply of mediators.
-/

@[expose] public section

namespace CoCulture.Consortium

variable {S X M ι : Type*} (K : Consortium S X M ι)

theorem rescale_nonneg {w : S → ℝ} {c : X ⊕ M → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hc : ∀ x, 0 ≤ c x) (x : X ⊕ M) : 0 ≤ K.rescale w c x := by
  cases x with
  | inl i => exact mul_nonneg (hw _) (hc _)
  | inr p => exact hc _

/-- Rescaling an all-alive state by weights with a zero and a positive entry yields a
mixed configuration. -/
theorem rescale_mixed {w : S → ℝ} {c : X ⊕ M → ℝ} (alive : K.AllAlive c)
    {s₀ s₁ : S} (h₀ : w s₀ = 0) (h₁ : 0 < w s₁) : K.Mixed (K.rescale w c) := by
  constructor
  · intro all
    obtain ⟨i, hi, hpos⟩ := all s₀
    simp [rescale, hi, h₀] at hpos
  · intro none
    obtain ⟨i, hi, hpos⟩ := alive s₁
    exact none s₁ ⟨i, hi, by simpa [rescale, hi] using mul_pos h₁ hpos⟩

variable [Fintype S] [DecidableEq S] [Fintype X] [Fintype M] [Fintype ι]
variable {C : StateClass} {c : X ⊕ M → ℝ}

/-- Rescaling an all-alive state in `C` along a non-constant vector orthogonal to the
exchange vectors yields a mixed state in `C`. -/
theorem exists_mixed_of_orthogonal (hc : K.InClass C c) (alive : K.AllAlive c)
    {d : S → ℝ} (horth : ∀ p, ∑ s, d s * K.exchange c s p = 0) {a b : S} (hab : d a ≠ d b) :
    ∃ c', K.InClass C c' ∧ K.Mixed c' := by
  obtain ⟨t, hw, ⟨s₀, h₀⟩, ⟨s₁, h₁⟩⟩ := exists_boundary_scale_of_ne d hab
  let w (s : S) := 1 + t * d s
  refine ⟨K.rescale w c, ⟨K.rescale_nonneg hw hc.1, fun i => ?_, fun p => ?_⟩,
    K.rescale_mixed alive h₀ h₁⟩
  · rw [K.drift_rescale_inl]
    exact (hc.2.1 i).mul_left (hw _)
  · have hcorr : ∑ s, (w s - 1) * K.exchange c s p = t * ∑ s, d s * K.exchange c s p := by
      simp only [w, add_sub_cancel_left, Finset.mul_sum, mul_assoc]
    rw [K.drift_rescale_inr, hcorr, horth p, mul_zero, add_zero]
    exact hc.2.2 p

/-- In a `C`-co-dependent consortium, every vector orthogonal to the exchange vectors at an
all-alive state in `C` is constant. -/
theorem orthogonal_const (hK : K.Codependent C) (hc : K.InClass C c) (alive : K.AllAlive c)
    {d : S → ℝ} (horth : ∀ p, ∑ s, d s * K.exchange c s p = 0) (a b : S) : d a = d b := by
  by_contra hab
  obtain ⟨c', hc', mixed⟩ := K.exists_mixed_of_orthogonal hc alive horth hab
  exact hK.2 c' hc' mixed

/-- In a `C`-co-dependent consortium with at least two strains whose free reactions
deplete the mediators, the exchange vectors at an all-alive state in `C` do not sum to
zero. -/
theorem exists_sum_exchange_ne_zero (hn : 2 ≤ Fintype.card S) (hK : K.Codependent C)
    (hfree : K.FreeDepletion) (hc : K.InClass C c) (alive : K.AllAlive c) :
    ∃ p, ∑ s, K.exchange c s p ≠ 0 := by
  by_contra! hsum
  have absent (p : M) : c (.inr p) = 0 := by
    refine hfree c hc.1 p ?_
    have h := (hc.2.2 p).nonneg
    rw [K.drift_eq_ownedDrift_add_freeDrift] at h
    have owned : ∑ s, K.ownedDrift c s (.inr p) = 0 := hsum p
    linarith
  have zero (s : S) (p : M) : K.exchange c s p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      K.exchange_nonneg_of_eq_zero hc.1 (absent p) s).mp (hsum p) s (Finset.mem_univ s)
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card S)
  have := K.orthogonal_const hK hc alive (d := fun s => if s = a then 1 else 0)
    (fun p => by simp [zero]) a b
  simp [hab.symm] at this

/-- In a `C`-co-dependent consortium with at least two strains whose free reactions
deplete the mediators, the exchange vectors at every all-alive state in `C` are linearly
independent. -/
theorem linearIndependent_exchange (hn : 2 ≤ Fintype.card S) (hK : K.Codependent C)
    (hfree : K.FreeDepletion) (hc : K.InClass C c) (alive : K.AllAlive c) :
    LinearIndependent ℝ (K.exchange c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have horth (p : M) : ∑ s, g s * K.exchange c s p = 0 := by
    simpa [Finset.sum_apply] using congrFun hg p
  obtain ⟨p, hp⟩ := K.exists_sum_exchange_ne_zero hn hK hfree hc alive
  have scaled : g i * ∑ s, K.exchange c s p = 0 := by
    rw [Finset.mul_sum, ← horth p]
    exact Finset.sum_congr rfl fun s _ => by rw [K.orthogonal_const hK hc alive horth s i]
  exact (mul_eq_zero.mp scaled).resolve_right hp

/-- A `C`-co-dependent consortium with at least two strains whose free reactions deplete
the mediators has at least as many mediators as strains. -/
theorem card_le_card_of_codependent (hn : 2 ≤ Fintype.card S) (hK : K.Codependent C)
    (hfree : K.FreeDepletion) : Fintype.card S ≤ Fintype.card M := by
  obtain ⟨c, hc, alive⟩ := hK.1
  simpa using (K.linearIndependent_exchange hn hK hfree hc alive).fintype_card_le_finrank

/-- Without any assumption on the free reactions, for example with an external supply of
mediators, a `C`-co-dependent consortium has at least `n - 1` mediators. -/
theorem card_le_card_add_one_of_codependent (hK : K.Codependent C) :
    Fintype.card S ≤ Fintype.card M + 1 := by
  by_contra! hlt
  obtain ⟨c, hc, alive⟩ := hK.1
  obtain ⟨d, hd, hsum, horth⟩ := exists_kernel_of_card_add_one_lt (K.exchange c) hlt
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  have const : ∑ s, d s = ∑ _s : S, d k :=
    Finset.sum_congr rfl fun s _ => K.orthogonal_const hK hc alive horth s k
  rw [const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have card : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card S ≠ 0 by omega)
  exact hk ((mul_eq_zero.mp hsum).resolve_left card)

end CoCulture.Consortium
