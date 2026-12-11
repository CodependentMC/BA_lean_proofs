module

public import CoCulture.Models.Autonomous
public import CoCulture.Models.SinglePhenotype

/-!
# Mismatched state classes

Brief announcement, Example 5.

## Paper statement

Consider the MIN with strains $s_1,s_2$ and no mediators, whose reactions are
$s_k\to2s_k$ with rate constant~$2$ and decay with rate constant~$1$. Its dynamics is
$\dot y_k=y_k$. The configuration in which every concentration is $1$ is an all-alive
quasi-steady state, since there are no mediators, and every equilibrium is all-dead.
Hence an all-alive quasi-steady state exists and no equilibrium is mixed, yet
$m=0<n=2$.

## Reading the Lean statements

Strains are indexed by `Fin 2` and mediators by the empty type `Empty`. The species $s_k$
is `.inl k`. See the [proof locations](PROOFS.md#mismatched-state-classes).

The network is a Lean `MIN`, which `MIN.toMINPS` identifies with a MIN of the paper (see
the [model](Model.lean)). The examples state the dynamics for the Lean `MIN` and the
conclusion for the MIN of the paper.
-/

@[expose] public section

namespace CoCulture.Paper.MismatchExample

/-- The reactions and rate constants of the example. -/
theorem network_eq :
    (Autonomous.network (Fin 2)).growthInput = (fun _ _ => 0) ∧
      (Autonomous.network (Fin 2)).growthRate = (fun _ => 2) ∧
      (Autonomous.network (Fin 2)).outputRate = (fun _ _ => 0) ∧
      (Autonomous.network (Fin 2)).decay = (fun _ => 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `ẏ_k = y_k`. -/
theorem dynamics (c : Fin 2 ⊕ Empty → ℝ) (k : Fin 2) :
    (Autonomous.network (Fin 2)).toConsortium.drift c (.inl k) = c (.inl k) :=
  Autonomous.drift_strain c k

/-- The configuration with all concentrations `1` is an all-alive quasi-steady state. -/
theorem allAlive_quasiSteady :
    (Autonomous.network (Fin 2)).toConsortium.InClass .quasiSteady (fun _ => 1) ∧
      (Autonomous.network (Fin 2)).toConsortium.AllAlive (fun _ => 1) :=
  ⟨Autonomous.inClass_quasiSteady_one, Autonomous.allAlive_one⟩

/-- No equilibrium is mixed. -/
theorem no_mixed_equilibrium (c : Fin 2 ⊕ Empty → ℝ)
    (h : (Autonomous.network (Fin 2)).toConsortium.IsEquilibrium c) :
    ¬ (Autonomous.network (Fin 2)).toConsortium.Mixed c :=
  Autonomous.not_mixed_of_isEquilibrium h

/-- `m = 0 < n = 2`. -/
theorem card_lt : Fintype.card Empty = 0 ∧ Fintype.card (Fin 2) = 2 :=
  ⟨Fintype.card_empty, Fintype.card_fin 2⟩

/-- As a MIN of the paper, the network has an all-alive quasi-steady state, and no
equilibrium is mixed. -/
theorem singlePhenotype_mismatch :
    (∃ c, (Autonomous.network (Fin 2)).toMINPS.toConsortium.InClass .quasiSteady c ∧
        (Autonomous.network (Fin 2)).toMINPS.toConsortium.AllAlive c) ∧
      ∀ c, (Autonomous.network (Fin 2)).toMINPS.toConsortium.IsEquilibrium c →
        ¬ (Autonomous.network (Fin 2)).toMINPS.toConsortium.Mixed c := by
  have h := (Autonomous.network (Fin 2)).relabeling_toMINPS
  have alive := h.exists_allAlive_iff .quasiSteady
  have mixed := h.forall_not_mixed_iff .equilibrium
  simp only [Consortium.inClass_equilibrium_iff] at mixed
  exact ⟨alive.mpr ⟨_, Autonomous.inClass_quasiSteady_one, Autonomous.allAlive_one⟩,
    mixed.mpr fun _ hc => Autonomous.not_mixed_of_isEquilibrium hc⟩

end CoCulture.Paper.MismatchExample
