module

public import CoCulture.Boolean.RBSupport

/-!
# ODE co-dependence does not transfer to the Boolean abstraction

The MIN-PS below has one phenotype per strain, no poisons, and no switches. Strain `k`
reproduces by `s_k + p_k → 2 s_k` with rate constant `2`, produces every mediator with
rate constant `1`, and every species decays with rate constant `1`. Its mass-action
dynamics is nds-co-dependent, and both phenotypes are viable. Its Boolean support
nevertheless has a mixed Boolean non-declining state: strain `0` and both mediators
present, strain `1` absent.
-/

@[expose] public section

open scoped NNReal

namespace CoCulture.Transfer

/-- The phenotypes: one per strain. -/
abbrev Phenotype : Fin 2 → Type := fun _ => Unit

/-- The unique phenotype of strain `k`. -/
abbrev phen (k : Fin 2) : Σ s, Phenotype s := ⟨k, ()⟩

/-- The transfer counterexample as a MIN-PS. -/
def network : MINPS (Fin 2) Phenotype (Fin 2) where
  poisons := ∅
  growthInput i := Pi.single i.1 1
  -- growthInput_not_poison _ _ _ := Finset.notMem_empty _ -- field removed from MINPS
  growthRate _ := 2
  growthRate_pos _ := by norm_num
  outputInput _ _ := 0
  outputRate _ _ := 1
  switchRate _ _ _ _ := 0
  switchRate_self _ _ _ := rfl
  poisonRate _ _ := 0
  poisonRate_poison _ _ h := absurd rfl h
  decay _ := 1
  decay_pos _ := by norm_num
  phenotypes_nonempty _ := ⟨()⟩

/-- The mass-action network of the transfer counterexample. -/
abbrev K := network.toConsortium

theorem chemMonomial_single (k : Fin 2) (z : Fin 2 → ℝ) :
    MINPS.chemMonomial (Pi.single k 1) z = z k := by
  simp only [MINPS.chemMonomial]
  rw [Finset.prod_eq_single k]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

theorem chemMonomial_zero (z : Fin 2 → ℝ) : MINPS.chemMonomial 0 z = 1 := by
  simp [MINPS.chemMonomial]

theorem flux_switch (c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ) (s : Fin 2) (i j : Unit)
    (q : Fin 2) : (network.reaction (.switch s i j q)).flux c = 0 := by
  simp [Reaction.flux, MINPS.reaction, network]

theorem flux_poison (c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ) (i : Σ s, Phenotype s) (x : Fin 2) :
    (network.reaction (.poison i x)).flux c = 0 := by
  simp [Reaction.flux, MINPS.reaction, network]

/-- `ẏ_k = y_k (2 z_k - 1)`. -/
theorem drift_strain (c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ) (k : Fin 2) :
    K.drift c (.inl (phen k)) = c (.inl (phen k)) * (2 * c (.inr k) - 1) := by
  simp only [CRN.drift, MINPS.toConsortium_reaction]
  rw [MINPS.Index.sum_eq]
  simp [flux_switch, flux_poison]
  simp [network, chemMonomial_single]
  ring

/-- `ż_k = y₀ + y₁ - 2 y_k z_k - z_k`. -/
theorem drift_chemical (c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ) (k : Fin 2) :
    K.drift c (.inr k) =
      c (.inl (phen 0)) + c (.inl (phen 1)) - 2 * c (.inl (phen k)) * c (.inr k) -
        c (.inr k) := by
  simp only [CRN.drift, MINPS.toConsortium_reaction]
  rw [MINPS.Index.sum_eq]
  simp [flux_switch, flux_poison, Fintype.sum_sigma]
  simp [network, chemMonomial_single, chemMonomial_zero]
  fin_cases k <;> simp <;> ring

theorem drift_balance (c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ) (k : Fin 2) :
    K.drift c (.inl (phen k)) + K.drift c (.inr k) =
      c (.inl (phen (1 - k))) - c (.inr k) := by
  rw [drift_strain, drift_chemical]
  fin_cases k <;> simp <;> ring

theorem present_iff (c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ) (k : Fin 2) :
    K.Present c k ↔ 0 < c (.inl (phen k)) := by
  constructor
  · rintro ⟨⟨s, ⟨⟩⟩, hs, hpos⟩
    simp only [MINPS.toConsortium_strainOf] at hs
    subst hs
    exact hpos
  · exact fun h => ⟨phen k, rfl, h⟩

/-- The configuration in which every concentration is `1 / 2` is an equilibrium. -/
theorem isEquilibrium_half : K.IsEquilibrium (fun _ => 1 / 2) := by
  refine ⟨fun _ => by norm_num, fun x => ?_⟩
  rcases x with ⟨k, ⟨⟩⟩ | k
  · rw [drift_strain]
    norm_num
  · rw [drift_chemical]
    norm_num

/-- Both phenotypes are viable: each has positive concentration and a nonnegative
derivative in some nonnegative configuration. -/
theorem viable (i : Σ s, Phenotype s) :
    ∃ c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ,
      (∀ x, 0 ≤ c x) ∧ 0 < c (.inl i) ∧ 0 ≤ K.drift c (.inl i) :=
  ⟨fun _ => 1 / 2, isEquilibrium_half.1, by norm_num, (isEquilibrium_half.2 _).ge⟩

theorem absent_of_absent {c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ} (h : K.IsNonDeclining c)
    (k : Fin 2) (other : c (.inl (phen (1 - k))) = 0) : c (.inl (phen k)) = 0 := by
  obtain ⟨hc, hdrift⟩ := h
  have balance := drift_balance c k
  rw [other] at balance
  have zk : c (.inr k) = 0 := by
    linarith [hdrift (.inl (phen k)), hdrift (.inr k), hc (.inr k)]
  have hk := hdrift (.inl (phen k))
  rw [drift_strain, zk] at hk
  linarith [hc (.inl (phen k))]

/-- The mass-action dynamics of the transfer counterexample is nds-co-dependent. -/
theorem ndsCodependent : K.NdsCodependent := by
  refine ⟨⟨_, isEquilibrium_half.isNonDeclining, fun k => (present_iff _ k).mpr (by norm_num)⟩,
    fun c h ⟨notAlive, notDead⟩ => ?_⟩
  simp only [Consortium.AllAlive, Consortium.AllDead, present_iff, not_forall, not_lt]
    at notAlive notDead
  obtain ⟨a, ha⟩ := notAlive
  obtain ⟨b, hb⟩ := notDead
  have za : c (.inl (phen a)) = 0 := le_antisymm ha (h.1 _)
  have hab : b = 1 - a := by
    fin_cases a <;> fin_cases b <;> simp_all
  have := absent_of_absent h b (by rw [hab, sub_sub_cancel]; exact za)
  linarith

/-- The Boolean state with strain `0` and both mediators present and strain `1` absent. -/
noncomputable def mixedState : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ := fun x =>
  if x = .inl (phen 1) then 0 else 1

/-- The mixed Boolean state satisfies the Boolean clauses of the support. -/
theorem mixedState_psi : rb_psi (network.support (fun _ _ _ => Finset.notMem_empty _)) mixedState := by
  classical
  refine ⟨fun p hp => ⟨hp, phen 0, ?_, by simp [rbval, mixedState]⟩, fun i hi => ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .produce (phen 0) p, ?_, rfl, ?_⟩
    · simp [MINPS.reaction, network]
    · simp [network]
  · refine ⟨hi, fun p _ => by simp [rbval, mixedState], fun x hx => ?_⟩
    simp [BINRB.poisonSet, MINPS.support, network] at hx
  · rintro i q j ⟨_, hsw⟩
    simp [network] at hsw

theorem mixedState_not_allAlive : ¬ rb_allAlive (network.support (fun _ _ _ => Finset.notMem_empty _)) mixedState := by
  intro h
  obtain ⟨⟨s, ⟨⟩⟩, hs, hv⟩ := h 1
  simp only [MINPS.support, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  subst hs
  simp [rbval, mixedState] at hv

theorem mixedState_not_allDead : ¬ rb_allDead (network.support (fun _ _ _ => Finset.notMem_empty _)) mixedState :=
  fun h => h 0 ⟨phen 0, by simp [MINPS.support], by simp [rbval, mixedState]⟩

/-- The transfer counterexample: an nds-co-dependent MIN-PS without dual-role mediators,
with viable phenotypes, whose Boolean support admits a mixed Boolean non-declining state. -/
theorem transferCounterexample :
    K.NdsCodependent ∧ (∀ i, ∃ c : (Σ s, Phenotype s) ⊕ Fin 2 → ℝ,
      (∀ x, 0 ≤ c x) ∧ 0 < c (.inl i) ∧ 0 ≤ K.drift c (.inl i)) ∧
    ∃ c, rb_psi (network.support (fun _ _ _ => Finset.notMem_empty _)) c ∧
      ¬ rb_allAlive (network.support (fun _ _ _ => Finset.notMem_empty _)) c ∧
      ¬ rb_allDead (network.support (fun _ _ _ => Finset.notMem_empty _)) c :=
  ⟨ndsCodependent, viable, mixedState, mixedState_psi, mixedState_not_allAlive,
    mixedState_not_allDead⟩

/-- In particular, the Boolean support is not Boolean co-dependent. -/
theorem not_boolCodep : ¬ rb_boolCodep (network.support (fun _ _ _ => Finset.notMem_empty _)) := fun h =>
  (h.1 mixedState mixedState_psi).elim mixedState_not_allAlive mixedState_not_allDead

end CoCulture.Transfer
