module

public import CoCulture.Models.MIN

/-!
# A co-dependent MIN with two strains and two mediators

Strains `s₀, s₁` and mediators `p₀, p₁` are both indexed by `Fin 2`. Strain `k`
reproduces by `s_k + p_k → 2 s_k` with rate constant `2` and produces every mediator by
`s_k → s_k + p_ℓ` with rate constant `1`. Every species decays with rate constant `1`.
Writing `y_k` and `z_k` for the concentrations of `s_k` and `p_k`, the dynamics is

  `ẏ_k = y_k (2 z_k - 1)` and `ż_k = y₀ + y₁ - 2 y_k z_k - z_k`.

Adding the two derivatives gives `ẏ_k + ż_k = y_{1-k} - z_k`. In a non-declining state
in which `s_{1-k}` is absent, this forces `z_k = 0` and then `y_k = 0`. Since the
configuration with all concentrations `1 / 2` is an all-alive equilibrium, the network is
`C`-co-dependent for every state class `C`.
-/

@[expose] public section

open scoped NNReal

namespace CoCulture.TwoStrain

/-- The two-strain MIN. -/
def network : MIN (Fin 2) (Fin 2) where
  growthInput k p := if p = k then 1 else 0
  growthRate _ := 2
  growthRate_pos _ := by norm_num
  outputInput _ _ := 0
  outputRate _ _ := 1
  decay _ := 1
  decay_pos _ := by norm_num

/-- The mass-action network of the two-strain MIN. -/
abbrev K : Consortium (Fin 2) (Fin 2) (Fin 2) (MIN.Index (Fin 2) (Fin 2)) :=
  network.toConsortium

theorem chemMonomial_growth (k : Fin 2) (z : Fin 2 → ℝ) :
    MIN.chemMonomial (network.growthInput k) z = z k := by
  simp only [MIN.chemMonomial, network]
  rw [Finset.prod_eq_single k]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

theorem chemMonomial_output (k p : Fin 2) (z : Fin 2 → ℝ) :
    MIN.chemMonomial (network.outputInput k p) z = 1 := by
  simp [MIN.chemMonomial, network]

/-- `ẏ_k = y_k (2 z_k - 1)`. -/
theorem drift_strain (c : Fin 2 ⊕ Fin 2 → ℝ) (k : Fin 2) :
    K.drift c (.inl k) = c (.inl k) * (2 * c (.inr k) - 1) := by
  rw [MIN.drift_strain, chemMonomial_growth]
  simp [network]

/-- `ż_k = y₀ + y₁ - 2 y_k z_k - z_k`. -/
theorem drift_chemical (c : Fin 2 ⊕ Fin 2 → ℝ) (k : Fin 2) :
    K.drift c (.inr k) =
      c (.inl 0) + c (.inl 1) - 2 * c (.inl k) * c (.inr k) - c (.inr k) := by
  rw [MIN.drift_chemical]
  simp only [MIN.exchange_eq, chemMonomial_growth, chemMonomial_output]
  fin_cases k <;> simp [network, Fin.sum_univ_two] <;> ring

theorem drift_balance (c : Fin 2 ⊕ Fin 2 → ℝ) (k : Fin 2) :
    K.drift c (.inl k) + K.drift c (.inr k) = c (.inl (1 - k)) - c (.inr k) := by
  rw [drift_strain, drift_chemical]
  fin_cases k <;> simp <;> ring

theorem present_iff (c : Fin 2 ⊕ Fin 2 → ℝ) (k : Fin 2) :
    K.Present c k ↔ 0 < c (.inl k) := by
  simp [Consortium.Present]

/-- The configuration in which every concentration is `1 / 2` is an equilibrium. -/
theorem isEquilibrium_half : K.IsEquilibrium (fun _ => 1 / 2) := by
  refine ⟨fun _ => by norm_num, fun x => ?_⟩
  rcases x with k | k
  · rw [drift_strain]
    norm_num
  · rw [drift_chemical]
    norm_num

theorem allAlive_half : K.AllAlive (fun _ => 1 / 2) := fun k => by
  rw [present_iff]
  norm_num

/-- In a non-declining state, the absence of one strain forces the absence of the other. -/
theorem absent_of_absent {c : Fin 2 ⊕ Fin 2 → ℝ} (h : K.IsNonDeclining c) (k : Fin 2)
    (other : c (.inl (1 - k)) = 0) : c (.inl k) = 0 := by
  obtain ⟨hc, hdrift⟩ := h
  have balance := drift_balance c k
  rw [other] at balance
  have zk : c (.inr k) = 0 := by linarith [hdrift (.inl k), hdrift (.inr k), hc (.inr k)]
  have hk := hdrift (.inl k)
  rw [drift_strain, zk] at hk
  linarith [hc (.inl k)]

/-- The two-strain MIN is nds-co-dependent. -/
theorem ndsCodependent : K.NdsCodependent := by
  refine ⟨⟨_, isEquilibrium_half.isNonDeclining, allAlive_half⟩, fun c h ⟨notAlive, notDead⟩ => ?_⟩
  simp only [Consortium.AllAlive, Consortium.AllDead, present_iff, not_forall,
    not_lt] at notAlive notDead
  obtain ⟨a, ha⟩ := notAlive
  obtain ⟨b, hb⟩ := notDead
  have za : c (.inl a) = 0 := le_antisymm ha (h.1 _)
  have hab : b = 1 - a := by
    fin_cases a <;> fin_cases b <;> simp_all
  have := absent_of_absent h b (by rw [hab, sub_sub_cancel]; exact za)
  linarith

/-- The two-strain MIN is `C`-co-dependent for every state class `C`. -/
theorem codependent (C : StateClass) : K.Codependent C :=
  K.codependent_of_equilibrium ⟨_, isEquilibrium_half, allAlive_half⟩ ndsCodependent.2 C

end CoCulture.TwoStrain
