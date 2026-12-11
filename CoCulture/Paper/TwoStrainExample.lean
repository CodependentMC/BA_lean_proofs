module

public import CoCulture.Models.TwoStrain
public import CoCulture.Models.SinglePhenotype

/-!
# A co-dependent MIN with two strains and two mediators

Brief announcement, Example 4.

## Paper statement

Consider the MIN with strains $s_1,s_2$ and mediators $p_1,p_2$, whose reactions are
$s_k+p_k\to2s_k$ with rate constant~$2$ and $s_k\to s_k+p_\ell$ with rate constant~$1$
for all $k,\ell\in\{1,2\}$, and decay with rate constant~$1$ for every species. Writing
$y_k$ and $z_k$ for the concentrations of $s_k$ and $p_k$, its dynamics is
$\dot y_k=y_k\,(2z_k-1)$ and $\dot z_k=y_1+y_2-2y_kz_k-z_k$. The configuration in which
every concentration is $1/2$ is an all-alive quasi-steady state. [...] By symmetry, no
quasi-steady state is mixed, and the network is co-dependent, with $m=n=2$.

## Reading the Lean statements

Strains and mediators are indexed by `Fin 2`, so $s_1,s_2$ are `0` and `1`. The species
$s_k$ is `.inl k` and the mediator $p_k$ is `.inr k`. See the
[proof locations](PROOFS.md#a-co-dependent-min-with-two-strains-and-two-mediators).

The network is a Lean `MIN`, which `MIN.toMINPS` identifies with a MIN of the paper (see
the [model](Model.lean)). The examples state the dynamics for the Lean `MIN` and the
conclusion for the MIN of the paper.
-/

@[expose] public section

namespace CoCulture.Paper.TwoStrainExample

/-- The reactions and rate constants of the example. -/
theorem network_eq :
    TwoStrain.network.growthInput = (fun k p => if p = k then 1 else 0) ∧
      TwoStrain.network.growthRate = (fun _ => 2) ∧
      TwoStrain.network.outputInput = (fun _ _ => 0) ∧
      TwoStrain.network.outputRate = (fun _ _ => 1) ∧
      TwoStrain.network.decay = (fun _ => 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `ẏ_k = y_k (2 z_k - 1)` and `ż_k = y₁ + y₂ - 2 y_k z_k - z_k`. -/
theorem dynamics (c : Fin 2 ⊕ Fin 2 → ℝ) (k : Fin 2) :
    TwoStrain.network.toConsortium.drift c (.inl k) = c (.inl k) * (2 * c (.inr k) - 1) ∧
      TwoStrain.network.toConsortium.drift c (.inr k) =
        c (.inl 0) + c (.inl 1) - 2 * c (.inl k) * c (.inr k) - c (.inr k) :=
  ⟨TwoStrain.drift_strain c k, TwoStrain.drift_chemical c k⟩

/-- The configuration with all concentrations `1 / 2` is an all-alive quasi-steady state. -/
theorem allAlive_quasiSteady :
    TwoStrain.network.toConsortium.InClass .quasiSteady (fun _ => 1 / 2) ∧
      TwoStrain.network.toConsortium.AllAlive (fun _ => 1 / 2) :=
  ⟨TwoStrain.network.toConsortium.inClass_of_isEquilibrium TwoStrain.isEquilibrium_half _,
    TwoStrain.allAlive_half⟩

/-- No quasi-steady state is mixed. -/
theorem no_mixed_quasiSteady (c : Fin 2 ⊕ Fin 2 → ℝ)
    (h : TwoStrain.network.toConsortium.InClass .quasiSteady c) :
    ¬ TwoStrain.network.toConsortium.Mixed c :=
  TwoStrain.ndsCodependent.2 c h.isNonDeclining

/-- As a MIN of the paper, the network is co-dependent, with `m = n = 2`. -/
theorem codependent :
    TwoStrain.network.toMINPS.toConsortium.Codependent .quasiSteady ∧
      Fintype.card (Fin 2) = 2 :=
  ⟨(TwoStrain.network.codependent_toMINPS_iff _).mpr (TwoStrain.codependent _),
    Fintype.card_fin 2⟩

end CoCulture.Paper.TwoStrainExample
