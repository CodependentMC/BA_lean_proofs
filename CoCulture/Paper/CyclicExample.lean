module

public import CoCulture.Models.Cyclic
public import CoCulture.Models.SinglePhenotype

/-!
# A cyclic co-dependent MIN for every n

Brief announcement, Example 3.

## Paper statement

Let $n\ge1$, and consider the MIN with strains $s_0,\dots,s_{n-1}$ and mediators
$p_0,\dots,p_{n-1}$, with indices modulo $n$. Its reactions are $s_k+p_k\to2s_k$ and
$s_k\to s_k+p_{k+1}$, both with rate constant~$2$, and decay with rate constant~$1$ for
every species. Its dynamics is $\dot y_k=y_k\,(2z_k-1)$ and
$\dot z_k=2y_{k-1}-2y_kz_k-z_k$. The configuration in which every concentration is $1/2$ is
an all-alive quasi-steady state. [...] Hence no quasi-steady state is mixed, and the
network is co-dependent, with $m=n$.

## Reading the Lean statements

Strains and mediators are both indexed by `Fin n`, whose arithmetic is modulo `n`, and
`[NeZero n]` encodes $n\ge1$. The species $s_k$ is `.inl k` and the mediator $p_k$ is
`.inr k`. See the [proof locations](PROOFS.md#a-cyclic-co-dependent-min-for-every-n).

The network is a Lean `MIN`, which `MIN.toMINPS` identifies with a MIN of the paper (see
the [model](Model.lean)). The examples state the dynamics for the Lean `MIN` and the
conclusion for the MIN of the paper.
-/

@[expose] public section

namespace CoCulture.Paper.CyclicExample

variable (n : ℕ) [NeZero n]

/-- The reactions and rate constants of the example. -/
theorem network_eq :
    (Cyclic.network n).growthInput = (fun k p => if p = k then 1 else 0) ∧
      (Cyclic.network n).growthRate = (fun _ => 2) ∧
      (Cyclic.network n).outputInput = (fun _ _ => 0) ∧
      (Cyclic.network n).outputRate = (fun k p => if p = k + 1 then 2 else 0) ∧
      (Cyclic.network n).decay = (fun _ => 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `ẏ_k = y_k (2 z_k - 1)` and `ż_k = 2 y_{k-1} - 2 y_k z_k - z_k`. -/
theorem dynamics (c : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    (Cyclic.network n).toConsortium.drift c (.inl k) = c (.inl k) * (2 * c (.inr k) - 1) ∧
      (Cyclic.network n).toConsortium.drift c (.inr k) =
        2 * c (.inl (k - 1)) - 2 * c (.inl k) * c (.inr k) - c (.inr k) :=
  ⟨Cyclic.drift_strain c k, Cyclic.drift_chemical c k⟩

/-- The configuration with all concentrations `1 / 2` is an all-alive quasi-steady state. -/
theorem allAlive_quasiSteady :
    (Cyclic.network n).toConsortium.InClass .quasiSteady (fun _ => 1 / 2) ∧
      (Cyclic.network n).toConsortium.AllAlive (fun _ => 1 / 2) :=
  ⟨(Cyclic.network n).toConsortium.inClass_of_isEquilibrium Cyclic.isEquilibrium_half _,
    Cyclic.allAlive_half⟩

/-- No quasi-steady state is mixed. -/
theorem no_mixed_quasiSteady (c : Fin n ⊕ Fin n → ℝ)
    (h : (Cyclic.network n).toConsortium.InClass .quasiSteady c) :
    ¬ (Cyclic.network n).toConsortium.Mixed c :=
  Cyclic.not_mixed h.isNonDeclining

/-- As a MIN of the paper, the network is co-dependent, with `m = n`. -/
theorem codependent :
    (Cyclic.network n).toMINPS.toConsortium.Codependent .quasiSteady ∧
      Fintype.card (Fin n) = n :=
  ⟨((Cyclic.network n).codependent_toMINPS_iff _).mpr (Cyclic.codependent _),
    Fintype.card_fin n⟩

end CoCulture.Paper.CyclicExample
