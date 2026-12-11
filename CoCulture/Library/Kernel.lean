module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic

/-!
# Weights from a vector

The lower bound rescales the strains of an all-alive state by weights `w = 1 + t • d`. If
`d` is not constant, a suitable `t` makes all weights nonnegative, with a zero and a
positive entry.

The flow lemma of the long version uses a nonzero `d` with zero sum, which is orthogonal to
the exchange vectors in all coordinates but one. Such a vector exists when there are fewer
mediators than strains. With fewer than `n - 1` mediators, it can be chosen orthogonal to
all exchange vectors.
-/

@[expose] public section

namespace CoCulture

variable {S M : Type*} [Fintype S] [Fintype M]

omit [Fintype S] in
/-- If the least entry `d lo` is negative and some entry exceeds it, the weights
`1 - d s / d lo` are nonnegative, vanish at `lo`, and are positive somewhere. -/
theorem exists_boundary_scale_of_min {d : S → ℝ} {lo hi : S} (least : ∀ s, d lo ≤ d s)
    (neg : d lo < 0) (lt : d lo < d hi) :
    ∃ t : ℝ, 0 < t ∧ (∀ s, 0 ≤ 1 + t * d s) ∧ (∃ s, 1 + t * d s = 0) ∧
      ∃ s, 0 < 1 + t * d s := by
  have ht : 0 < (-d lo)⁻¹ := inv_pos.mpr (neg_pos.mpr neg)
  have hcancel : (-d lo)⁻¹ * d lo = -1 := by
    rw [inv_mul_eq_div, div_eq_iff (neg_ne_zero.mpr neg.ne)]
    ring
  refine ⟨(-d lo)⁻¹, ht, fun s => ?_, ⟨lo, by linarith⟩, ⟨hi, ?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left (least s) ht.le]
  · linarith [mul_lt_mul_of_pos_left lt ht]

/-- A non-constant vector `d` yields nonnegative weights `1 + t * d s` with a zero and a
positive entry. -/
theorem exists_boundary_scale_of_ne (d : S → ℝ) {a b : S} (hab : d a ≠ d b) :
    ∃ t : ℝ, (∀ s, 0 ≤ 1 + t * d s) ∧ (∃ s, 1 + t * d s = 0) ∧ ∃ s, 0 < 1 + t * d s := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨a, Finset.mem_univ a⟩
  obtain ⟨lo, -, least⟩ := Finset.exists_min_image Finset.univ d hne
  obtain ⟨hi, -, most⟩ := Finset.exists_max_image Finset.univ d hne
  have lt : d lo < d hi := by
    rcases hab.lt_or_gt with h | h
    · exact (least a (Finset.mem_univ a)).trans_lt (h.trans_le (most b (Finset.mem_univ b)))
    · exact (least b (Finset.mem_univ b)).trans_lt (h.trans_le (most a (Finset.mem_univ a)))
  by_cases neg : d lo < 0
  · obtain ⟨t, -, h⟩ :=
      exists_boundary_scale_of_min (fun s => least s (Finset.mem_univ s)) neg lt
    exact ⟨t, h⟩
  · replace neg := not_lt.mp neg
    obtain ⟨t, -, hw, ⟨s₀, h₀⟩, ⟨s₁, h₁⟩⟩ := exists_boundary_scale_of_min (d := -d) (lo := hi)
      (hi := lo) (fun s => neg_le_neg (most s (Finset.mem_univ s)))
      (by simp only [Pi.neg_apply]; linarith) (neg_lt_neg lt)
    simp only [Pi.neg_apply, mul_neg] at hw h₀ h₁
    exact ⟨-t, fun s => by linarith [hw s], ⟨s₀, by linarith⟩, ⟨s₁, by linarith⟩⟩

/-- A nonzero vector with zero sum yields nonnegative weights `1 + t * d s`, with `t > 0`,
that have a zero and a positive entry. -/
theorem exists_boundary_scale (d : S → ℝ) (hd : d ≠ 0) (hsum : ∑ s, d s = 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ s, 0 ≤ 1 + t * d s) ∧ (∃ s, 1 + t * d s = 0) ∧
      ∃ s, 0 < 1 + t * d s := by
  classical
  have hne : (Finset.univ : Finset S).Nonempty := by
    by_contra h
    exact hd (funext fun s => absurd ⟨s, Finset.mem_univ s⟩ h)
  obtain ⟨lo, -, least⟩ := Finset.exists_min_image Finset.univ d hne
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  have hlo : d lo < 0 := by
    by_contra! hz
    have nonneg (s : S) : 0 ≤ d s := hz.trans (least s (Finset.mem_univ s))
    exact hk ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => nonneg s).mp hsum k (by simp))
  obtain ⟨hi, hhi⟩ : ∃ hi, 0 ≤ d hi := by
    by_contra! neg
    have := Finset.sum_lt_sum_of_nonempty hne fun s _ => neg s
    simp [hsum] at this
  exact exists_boundary_scale_of_min (fun s => least s (Finset.mem_univ s)) hlo
    (hlo.trans_le hhi)

/-- With fewer than `n - 1` mediators, some nonzero `d` with zero sum is orthogonal to all
exchange vectors. -/
theorem exists_kernel_of_card_add_one_lt (v : S → M → ℝ)
    (h : Fintype.card M + 1 < Fintype.card S) :
    ∃ d : S → ℝ, d ≠ 0 ∧ ∑ s, d s = 0 ∧ ∀ p, ∑ s, d s * v s p = 0 := by
  classical
  let u (s : S) : Option M → ℝ := fun o => o.elim 1 (v s)
  have dep : ¬ LinearIndependent ℝ u := by
    intro independent
    have bound := independent.fintype_card_le_finrank
    simp at bound
    omega
  obtain ⟨a, rel, k, hk⟩ := Fintype.not_linearIndependent_iff.mp dep
  have coord (o : Option M) : ∑ s, a s * u s o = 0 := by
    simpa [Finset.sum_apply] using congrFun rel o
  refine ⟨a, fun h0 => hk (congrFun h0 k), by simpa [u] using coord none,
    fun p => by simpa [u] using coord (some p)⟩

/-- With fewer mediators than strains, and at least two strains, some nonzero `d` with zero
sum is orthogonal to all exchange vectors except in one coordinate, where its product is
nonnegative. -/
theorem exists_kernel_of_card_lt (v : S → M → ℝ) (hn : 2 ≤ Fintype.card S)
    (h : Fintype.card M < Fintype.card S) :
    ∃ d : S → ℝ, d ≠ 0 ∧ ∑ s, d s = 0 ∧ ∀ p, 0 ≤ ∑ s, d s * v s p := by
  classical
  cases isEmpty_or_nonempty M with
  | inl empty =>
    let u (_ : S) : Unit → ℝ := fun _ => 1
    have dep : ¬ LinearIndependent ℝ u := by
      intro independent
      have bound := independent.fintype_card_le_finrank
      simp at bound
      omega
    obtain ⟨a, rel, k, hk⟩ := Fintype.not_linearIndependent_iff.mp dep
    refine ⟨a, fun h0 => hk (congrFun h0 k), ?_, fun p => isEmptyElim p⟩
    simpa [u, Finset.sum_apply] using congrFun rel ()
  | inr inhabited =>
    obtain ⟨p₀⟩ := inhabited
    let u (s : S) : M → ℝ := fun p => if p = p₀ then 1 else v s p
    have dep : ¬ LinearIndependent ℝ u := by
      intro independent
      have bound := independent.fintype_card_le_finrank
      simp at bound
      omega
    obtain ⟨a, rel, k, hk⟩ := Fintype.not_linearIndependent_iff.mp dep
    have coord (p : M) : ∑ s, a s * u s p = 0 := by
      simpa [Finset.sum_apply] using congrFun rel p
    have sumA : ∑ s, a s = 0 := by simpa [u] using coord p₀
    let sign : ℝ := if 0 ≤ ∑ s, a s * v s p₀ then 1 else -1
    refine ⟨fun s => sign * a s, fun h0 => ?_, ?_, fun p => ?_⟩
    · have := congrFun h0 k
      simp only [Pi.zero_apply, mul_eq_zero, sign] at this
      split at this <;> simp_all
    · simp [← Finset.mul_sum, sumA]
    · simp only [mul_assoc, ← Finset.mul_sum]
      by_cases hp : p = p₀
      · subst hp
        dsimp only [sign]
        split <;> nlinarith
      · have hz : ∑ s, a s * v s p = 0 := by simpa [u, hp] using coord p
        simp [hz]

/-- Flow lemma: with fewer mediators than strains, and at least two strains, there are
nonnegative weights with a zero and a positive entry that do not decrease the total
impact `∑ s, w s * v s p` on any mediator `p`. -/
theorem exists_boundary_weights (v : S → M → ℝ) (hn : 2 ≤ Fintype.card S)
    (h : Fintype.card M < Fintype.card S) :
    ∃ w : S → ℝ, (∀ s, 0 ≤ w s) ∧ (∃ s, w s = 0) ∧ (∃ s, 0 < w s) ∧
      ∀ p, ∑ s, v s p ≤ ∑ s, w s * v s p := by
  obtain ⟨d, hd, hsum, horth⟩ := exists_kernel_of_card_lt v hn h
  obtain ⟨t, ht, hw, h₀, h₁⟩ := exists_boundary_scale d hd hsum
  refine ⟨fun s => 1 + t * d s, hw, h₀, h₁, fun p => ?_⟩
  have : ∑ s, (1 + t * d s) * v s p = ∑ s, v s p + t * ∑ s, d s * v s p := by
    simp only [add_mul, one_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [this]
  linarith [mul_nonneg ht.le (horth p)]

end CoCulture
