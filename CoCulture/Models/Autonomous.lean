module

public import CoCulture.Models.MIN

/-!
# Strains that need no mediators

Every strain reproduces by `s → 2 s` with rate constant `2` and decays with rate
constant `1`, and there are no mediators. Every strain then grows by `ẏ_s = y_s`. The
configuration with all concentrations `1` is an all-alive non-declining state, and every
equilibrium is all-dead.
-/

@[expose] public section

namespace CoCulture.Autonomous

variable (S : Type*) [Fintype S] [DecidableEq S]

/-- The MIN whose strains reproduce without ingredients, with no mediators. -/
def network : MIN S Empty where
  growthInput _ := 0
  growthRate _ := 2
  growthRate_pos _ := by norm_num
  outputInput _ _ := 0
  outputRate _ _ := 0
  decay _ := 1
  decay_pos _ := by norm_num

variable {S}

/-- `ẏ_s = y_s`. -/
theorem drift_strain (c : S ⊕ Empty → ℝ) (s : S) :
    (network S).toConsortium.drift c (.inl s) = c (.inl s) := by
  rw [MIN.drift_strain]
  simp [network, MIN.chemMonomial]
  norm_num

theorem isNonDeclining_one : (network S).toConsortium.IsNonDeclining (fun _ => 1) :=
  ⟨fun _ => zero_le_one, fun
    | .inl s => by rw [drift_strain]; norm_num
    | .inr p => p.elim⟩

/-- Without mediators, the configuration with all concentrations `1` is quasi-steady. -/
theorem inClass_quasiSteady_one :
    (network S).toConsortium.InClass .quasiSteady (fun _ => 1) :=
  ⟨fun _ => zero_le_one, fun s => isNonDeclining_one.2 (.inl s), fun p => p.elim⟩

omit [Fintype S] in
theorem allAlive_one : (network S).toConsortium.AllAlive (fun _ => 1) :=
  fun s => ⟨s, rfl, one_pos⟩

/-- Every equilibrium is all-dead, so no equilibrium is mixed. -/
theorem not_mixed_of_isEquilibrium {c : S ⊕ Empty → ℝ}
    (h : (network S).toConsortium.IsEquilibrium c) : ¬ (network S).toConsortium.Mixed c := by
  rintro ⟨-, notDead⟩
  refine notDead fun s ⟨i, _, hpos⟩ => ?_
  have := h.2 (.inl i)
  rw [drift_strain] at this
  linarith

end CoCulture.Autonomous
