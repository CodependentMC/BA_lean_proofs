module

public import CoCulture.Boolean.BIN
public import CoCulture.Models.MIN

/-!
# Soundness of the Boolean abstraction of a MIN

The Boolean support of a MIN records which strains produce, consume, or need which
mediators. A strain *produces* `p` if it has a production reaction for `p` with positive
net change of `p`. It *consumes* `p` if `p` is an ingredient of its reproduction or if one
of its production reactions has a negative net change of `p`.

Every non-declining state of the mass-action dynamics satisfies the Boolean clauses:
a present strain has all its ingredients, and a present mediator has a present producer.
-/

@[expose] public section

open scoped NNReal

namespace CoCulture.MIN

variable {S M : Type*} [Fintype S] [Fintype M] [DecidableEq S] [DecidableEq M]
variable (N : MIN S M)

/-- The net change of `p` when strain `s` produces `q`. -/
def outputChange (s : S) (q p : M) : ℝ :=
  (if p = q then 1 else 0) - (N.outputInput s q p : ℝ)

/-- The Boolean support of a MIN. -/
noncomputable def support : BIN S M where
  prod s p := 0 < N.outputRate s p ∧ 0 < N.outputChange s p p
  cons s p := 0 < N.growthInput s p ∨ ∃ q, 0 < N.outputRate s q ∧ N.outputChange s q p < 0
  ing s p := 0 < N.growthInput s p
  dec_prod := fun _ _ => Classical.propDecidable _
  dec_cons := fun _ _ => Classical.propDecidable _
  dec_ing := fun _ _ => Classical.propDecidable _
  ing_implies_cons := fun _ _ h => Or.inl h

omit [DecidableEq M] in
theorem chemMonomial_nonneg (A : M → ℝ≥0) {z : M → ℝ} (hz : ∀ p, 0 ≤ z p) :
    0 ≤ chemMonomial A z :=
  Finset.prod_nonneg fun p _ => Real.rpow_nonneg (hz p) _

/-- Every non-declining state of a MIN satisfies the Boolean clauses of its support. -/
theorem soudnessBIN (c : S ⊕ M → ℝ) (hnds : N.toConsortium.IsNonDeclining c) :
    psi N.support c := by
  classical
  obtain ⟨hc, hdrift⟩ := hnds
  let z (p : M) := c (.inr p)
  have hz (p : M) : 0 ≤ z p := hc (.inr p)
  constructor
  · intro s present
    refine ⟨present, fun p hp => ?_⟩
    have hs : 0 < c (.inl s) := by simpa [bval] using present
    have ing : 0 < N.growthInput s p := (Finset.mem_filter.mp hp).2
    have h := hdrift (.inl s)
    rw [N.drift_strain] at h
    have loss : (0 : ℝ) < N.decay (.inl s) := by exact_mod_cast N.decay_pos (.inl s)
    suffices 0 < z p by simpa [z, bval] using this
    by_contra! hzero
    have zero : z p = 0 := le_antisymm hzero (hz p)
    have factor : chemMonomial (N.growthInput s) z = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) (by
        rw [zero, Real.zero_rpow]
        exact_mod_cast ing.ne')
    simp only [z] at factor
    rw [factor, mul_zero, zero_sub] at h
    nlinarith [mul_pos hs loss]
  · intro p present
    refine ⟨present, ?_⟩
    have hp : 0 < c (.inr p) := by simpa [bval] using present
    by_contra! absent
    have perStrain (s : S) : N.toConsortium.exchange c s p ≤ 0 := by
      rw [N.exchange_eq]
      by_cases hs : 0 < c (.inl s)
      · have noProd : ¬ N.support.prod s p := by
          intro h
          exact absent s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) (by simpa [bval] using hs)
        apply mul_nonpos_of_nonneg_of_nonpos hs.le
        apply sub_nonpos.mpr
        refine le_trans (Finset.sum_nonpos fun q _ => ?_)
          (mul_nonneg (mul_nonneg (N.growthRate s).coe_nonneg (chemMonomial_nonneg _ hz))
            (N.growthInput s p).coe_nonneg)
        by_cases inactive : N.outputRate s q = 0
        · simp [inactive]
        · have net : (if p = q then (1 : ℝ) else 0) - N.outputInput s q p ≤ 0 := by
            by_cases same : p = q
            · subst q
              exact le_of_not_gt fun h =>
                noProd ⟨pos_iff_ne_zero.mpr inactive, by simpa [outputChange] using h⟩
            · simp [same]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (N.outputRate s q).coe_nonneg (chemMonomial_nonneg _ hz)) net
      · have zero := le_antisymm (le_of_not_gt hs) (hc (.inl s))
        simp [zero]
    have total := Finset.sum_nonpos (s := Finset.univ) fun s _ => perStrain s
    have loss : (0 : ℝ) < N.decay (.inr p) := by exact_mod_cast N.decay_pos (.inr p)
    have h := hdrift (.inr p)
    rw [N.drift_chemical] at h
    linarith [mul_pos loss hp]

end CoCulture.MIN
