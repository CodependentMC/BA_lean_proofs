module

public import CoCulture.Library.Bounds
public import CoCulture.Models.MINPS

/-!
# The lower bound on the number of mediators

Brief announcement, Theorem 2.

## Paper statement

Let $n\ge2$. In a co-dependent MIN, the exchange vectors $e_s(c)$, $s\in S$, are linearly
independent at every all-alive quasi-steady state $c$. In particular, the network has
$m\ge n$ mediators.

The same proof gives the bound if quasi-steady states are replaced by configurations with
$\dot y\ge0$ and $\dot z\ge0$, or by equilibria, in which $\dot y=0$ and $\dot z=0$.

## Reading the Lean statements

`Fintype.card S` is the number $n$ of strains and `Fintype.card M` the number $m$ of
mediators. `LinearIndependent ℝ (N.toConsortium.exchange c)` states that the family
$(e_s(c))_{s\in S}$ of vectors in `M → ℝ` is linearly independent. Co-dependence is
`Codependent StateClass.quasiSteady`, and the quasi-steady states are the configurations
in `InClass StateClass.quasiSteady` (see the [model](Model.lean)). The last two statements
hold for every state class `C`, which is one of the four combinations of
`Trend.nondecreasing` ($\ge0$) and `Trend.constant` ($=0$) for the strains and for the
mediators; `StateClass.nonDeclining` ($\dot y\ge0$ and $\dot z\ge0$) and
`StateClass.equilibrium` ($\dot y=0$ and $\dot z=0$) give the two variants. The statements apply the bound for
consortia, which also requires that the free reactions deplete the mediators
(`FreeDepletion`). In a MIN, the free reactions are the mediator decays, which satisfy
this requirement. The MIN of the paper is the Lean `MINPS` (see the [model](Model.lean)).
See the [proof locations](PROOFS.md#the-lower-bound-on-the-number-of-mediators).
-/

@[expose] public section

namespace CoCulture.Paper.MediatorBound

variable {S : Type*} {H : S → Type*} {M : Type*} [Fintype S] [∀ s, Fintype (H s)]
  [Fintype M] [DecidableEq S] [∀ s, DecidableEq (H s)] [DecidableEq M]

/-- In a co-dependent MIN with at least two strains, the exchange vectors at every
all-alive quasi-steady state are linearly independent. -/
theorem linearIndependent_exchange (N : MINPS S H M) (hn : 2 ≤ Fintype.card S)
    (h : N.toConsortium.Codependent .quasiSteady) {c : (Σ s, H s) ⊕ M → ℝ}
    (hc : N.toConsortium.InClass .quasiSteady c) (alive : N.toConsortium.AllAlive c) :
    LinearIndependent ℝ (N.toConsortium.exchange c) :=
  N.toConsortium.linearIndependent_exchange hn h N.freeDepletion hc alive

/-- Every co-dependent MIN with at least two strains has `m ≥ n`. -/
theorem card_le_card (N : MINPS S H M) (hn : 2 ≤ Fintype.card S)
    (h : N.toConsortium.Codependent .quasiSteady) : Fintype.card S ≤ Fintype.card M :=
  N.toConsortium.card_le_card_of_codependent hn h N.freeDepletion

/-- In a `C`-co-dependent MIN with at least two strains, the exchange vectors at every
all-alive state in `C` are linearly independent. -/
theorem linearIndependent_exchange_of_stateClass (N : MINPS S H M) (C : StateClass)
    (hn : 2 ≤ Fintype.card S) (h : N.toConsortium.Codependent C)
    {c : (Σ s, H s) ⊕ M → ℝ} (hc : N.toConsortium.InClass C c)
    (alive : N.toConsortium.AllAlive c) : LinearIndependent ℝ (N.toConsortium.exchange c) :=
  N.toConsortium.linearIndependent_exchange hn h N.freeDepletion hc alive

/-- Every `C`-co-dependent MIN with at least two strains has `m ≥ n`. -/
theorem card_le_card_of_stateClass (N : MINPS S H M) (C : StateClass) (hn : 2 ≤ Fintype.card S)
    (h : N.toConsortium.Codependent C) : Fintype.card S ≤ Fintype.card M :=
  N.toConsortium.card_le_card_of_codependent hn h N.freeDepletion

end CoCulture.Paper.MediatorBound
