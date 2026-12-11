module

public import CoCulture.Models.MIN

/-!
# A cyclic co-dependent MIN with `n` strains and `n` mediators

Strains `s_k` and mediators `p_k` are indexed by `Fin n`, with arithmetic modulo `n`.
Strain `k` reproduces by `s_k + p_k → 2 s_k` and produces the next mediator by
`s_k → s_k + p_{k+1}`, both with rate constant `2`. Every species decays with rate
constant `1`. Writing `y_k` and `z_k` for the concentrations of `s_k` and `p_k`, the
dynamics is

  `ẏ_k = y_k (2 z_k - 1)` and `ż_k = 2 y_{k-1} - 2 y_k z_k - z_k`.

The configuration with all concentrations `1 / 2` is an all-alive equilibrium. In a
non-declining state in which `s_{k-1}` is absent, `ż_k = -(2 y_k + 1) z_k ≥ 0` forces
`z_k = 0`, and then `ẏ_k = -y_k ≥ 0` forces `y_k = 0`. Going around the cycle, every strain
is absent. Hence no non-declining state is mixed, and the network is `C`-co-dependent for
every state class `C`.
-/

@[expose] public section

open scoped NNReal

namespace CoCulture.Cyclic

variable (n : ℕ) [NeZero n]

/-- The cyclic MIN with `n` strains and `n` mediators. -/
def network : MIN (Fin n) (Fin n) where
  growthInput k p := if p = k then 1 else 0
  growthRate _ := 2
  growthRate_pos _ := by norm_num
  outputInput _ _ := 0
  outputRate k p := if p = k + 1 then 2 else 0
  decay _ := 1
  decay_pos _ := by norm_num

/-- The mass-action network of the cyclic MIN. -/
abbrev K : Consortium (Fin n) (Fin n) (Fin n) (MIN.Index (Fin n) (Fin n)) :=
  (network n).toConsortium

variable {n}

theorem chemMonomial_growth (k : Fin n) (z : Fin n → ℝ) :
    MIN.chemMonomial ((network n).growthInput k) z = z k := by
  simp only [MIN.chemMonomial, network]
  rw [Finset.prod_eq_single k]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

theorem chemMonomial_output (k p : Fin n) (z : Fin n → ℝ) :
    MIN.chemMonomial ((network n).outputInput k p) z = 1 := by
  simp [MIN.chemMonomial, network]

theorem outputRate_eq (s p : Fin n) :
    ((network n).outputRate s p : ℝ) = if s = p - 1 then 2 else 0 := by
  have succ : (p = s + 1) ↔ (s = p - 1) := by rw [eq_sub_iff_add_eq, eq_comm]
  by_cases h : s = p - 1
  · simp [network, succ.mpr h]
  · simp [network, mt succ.mp h, h]

theorem growthInput_eq (s p : Fin n) :
    ((network n).growthInput s p : ℝ) = if s = p then 1 else 0 := by
  by_cases h : s = p
  · simp [network, h]
  · simp [network, Ne.symm h, h]

/-- Strain `s` produces `p_{s+1}` and consumes `p_s`. -/
theorem exchange_eq (c : Fin n ⊕ Fin n → ℝ) (s p : Fin n) :
    (K n).exchange c s p =
      (if s = p - 1 then 2 * c (.inl s) else 0) -
        (if s = p then 2 * c (.inl s) * c (.inr s) else 0) := by
  rw [MIN.exchange_eq, chemMonomial_growth]
  simp only [chemMonomial_output]
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [network, Ne.symm hq]) (by simp)]
  rw [outputRate_eq, growthInput_eq]
  simp only [network]
  split_ifs <;> simp <;> ring

/-- `ẏ_k = y_k (2 z_k - 1)`. -/
theorem drift_strain (c : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    (K n).drift c (.inl k) = c (.inl k) * (2 * c (.inr k) - 1) := by
  rw [MIN.drift_strain, chemMonomial_growth]
  simp [network]

/-- `ż_k = 2 y_{k-1} - 2 y_k z_k - z_k`. -/
theorem drift_chemical (c : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    (K n).drift c (.inr k) =
      2 * c (.inl (k - 1)) - 2 * c (.inl k) * c (.inr k) - c (.inr k) := by
  rw [MIN.drift_chemical]
  simp only [exchange_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp [network]

theorem present_iff (c : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    (K n).Present c k ↔ 0 < c (.inl k) := by
  simp [Consortium.Present]

/-- The configuration in which every concentration is `1 / 2` is an equilibrium. -/
theorem isEquilibrium_half : (K n).IsEquilibrium (fun _ => 1 / 2) := by
  refine ⟨fun _ => by norm_num, fun x => ?_⟩
  rcases x with k | k
  · rw [drift_strain]
    norm_num
  · rw [drift_chemical]
    norm_num

theorem allAlive_half : (K n).AllAlive (fun _ => 1 / 2) := fun k => by
  rw [present_iff]
  norm_num

/-- In a non-declining state, the absence of `s_k` forces the absence of `s_{k+1}`. -/
theorem absent_succ {c : Fin n ⊕ Fin n → ℝ} (h : (K n).IsNonDeclining c) {k : Fin n}
    (absent : c (.inl k) = 0) : c (.inl (k + 1)) = 0 := by
  obtain ⟨hc, hdrift⟩ := h
  have hz := hdrift (.inr (k + 1))
  rw [drift_chemical, add_sub_cancel_right, absent] at hz
  have z0 : c (.inr (k + 1)) = 0 := by
    nlinarith [hc (.inr (k + 1)), hc (.inl (k + 1)),
      mul_nonneg (hc (.inl (k + 1))) (hc (.inr (k + 1)))]
  have hy := hdrift (.inl (k + 1))
  rw [drift_strain, z0] at hy
  linarith [hc (.inl (k + 1))]

open Fin.NatCast in
/-- In a non-declining state, the absence of one strain forces the absence of all. -/
theorem absent_all {c : Fin n ⊕ Fin n → ℝ} (h : (K n).IsNonDeclining c) {k : Fin n}
    (absent : c (.inl k) = 0) (j : Fin n) : c (.inl j) = 0 := by
  have step (i : ℕ) : c (.inl (k + (i : Fin n))) = 0 := by
    induction i with
    | zero => simpa using absent
    | succ i ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact absent_succ h ih
  simpa using step (j - k).val

/-- No non-declining state is mixed. -/
theorem not_mixed {c : Fin n ⊕ Fin n → ℝ} (h : (K n).IsNonDeclining c) :
    ¬ (K n).Mixed c := by
  rintro ⟨notAlive, notDead⟩
  simp only [Consortium.AllAlive, present_iff, not_forall, not_lt] at notAlive
  obtain ⟨k, hk⟩ := notAlive
  refine notDead fun j hj => ?_
  rw [present_iff, absent_all h (le_antisymm hk (h.1 _)) j] at hj
  exact lt_irrefl 0 hj

/-- The cyclic MIN is `C`-co-dependent for every state class `C`. -/
theorem codependent (C : StateClass) : (K n).Codependent C :=
  (K n).codependent_of_equilibrium ⟨_, isEquilibrium_half, allAlive_half⟩
    (fun _ h => not_mixed h) C

end CoCulture.Cyclic
