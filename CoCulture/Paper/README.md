# From the brief announcement to Lean

Start with the result you want to review. **Statement and proof** opens the Lean file
linked by its badge in the PDF. Each file quotes the paper statement, explains how to
read the Lean statement, and gives the full Lean statement and its proof.
**Proof locations** links to the underlying definitions and proofs.

[Results](#results) · [Definitions](#definitions) ·
[Notation](#reading-the-lean-statements) · [Verification](#verification) ·
[Long version](#results-of-the-long-version)

## Results

| Result | Statement and proof | Proof locations |
| --- | --- | --- |
| The model (Section 2) | [Model](Model.lean) | [Underlying definitions](PROOFS.md#the-model) |
| Linearity in the strains (Lemma 1) | [Linearity](Linearity.lean) | [Underlying proofs](PROOFS.md#linearity-in-the-strains) |
| The lower bound on the number of mediators (Theorem 2) | [MediatorBound](MediatorBound.lean) | [Underlying proofs](PROOFS.md#the-lower-bound-on-the-number-of-mediators) |
| The bound with an external supply (Section 4) | [SupplyBound](SupplyBound.lean) | [Underlying proofs](PROOFS.md#the-bound-with-an-external-supply) |
| A cyclic co-dependent MIN for every $n$ (Example 3) | [CyclicExample](CyclicExample.lean) | [Underlying proofs](PROOFS.md#a-cyclic-co-dependent-min-for-every-n) |
| A co-dependent MIN with two strains and two mediators (Example 4) | [TwoStrainExample](TwoStrainExample.lean) | [Underlying proofs](PROOFS.md#a-co-dependent-min-with-two-strains-and-two-mediators) |
| Mismatched state classes (Example 5) | [MismatchExample](MismatchExample.lean) | [Underlying proofs](PROOFS.md#mismatched-state-classes) |

## Definitions

| Paper definition | Lean declaration |
| --- | --- |
| Mass-action vector field | [`CRN.drift`](../Library/MassAction.lean#L60) |
| Microbial interaction network (MIN) | [`MINPS`](../Models/MINPS.lean#L28) |
| A strain with a single phenotype | [`MIN`](../Models/MIN.lean#L27) and [`MIN.toMINPS`](../Models/SinglePhenotype.lean#L35) |
| Reactions belonging to a strain | [`Consortium`](../Library/Consortium.lean#L93) |
| Exchange vector | [`Consortium.exchange`](../Library/Consortium.lean#L159) |
| Equilibrium | [`CRN.IsEquilibrium`](../Library/MassAction.lean#L68) |
| Quasi-steady state | [`StateClass.quasiSteady`](../Library/Consortium.lean#L87) in [`Consortium.InClass`](../Library/Consortium.lean#L140) |
| Co-dependence | [`Consortium.Codependent`](../Library/Consortium.lean#L145) for [`StateClass.quasiSteady`](../Library/Consortium.lean#L87) |

## Reading the Lean statements

| In the paper | In the formalization |
| --- | --- |
| A MIN and its mass-action ODE | `N : MINPS S H M` and the network `N.toConsortium`. Its vector field `N.toConsortium.drift c x` is computed from the reactions `N.reaction`. The Lean name refers to phenotype switching, which the paper includes in its MINs. |
| A MIN in which every strain has a single phenotype and there are no poisons | `N : MIN S M`, with species `S ⊕ M`. `N.toMINPS` is the corresponding `MINPS`, with the same vector field up to relabeling `s` as `⟨s, ()⟩`, and the same co-dependence. The examples are stated this way. |
| Strains, phenotypes, mediators | Finite types `S`, `H s`, and `M`, with `[Fintype _]` and `[DecidableEq _]`. |
| $n$ and $m$ | `Fintype.card S` and `Fintype.card M`. |
| A configuration $c=(y,z)$ | `c : X ⊕ M → ℝ`, with strain species `.inl i` and mediators `.inr p`; equivalently `Sum.elim y z`. |
| Rate constants | Values in `ℝ≥0`. Reproduction and decay rate constants are positive; a production, switching, or poisoning reaction with rate constant `0` is absent. |
| Consumed mediators | $A_i$ and $A_{i,p}$ are vectors `M → ℝ≥0`; `growthInput_not_poison` states that $A_i$ vanishes on the poisons. |
| Quasi-steady states and equilibria | Nonnegativity of `c` is part of `InClass` and `IsEquilibrium`. |
| Quasi-steady states and co-dependence | `InClass StateClass.quasiSteady c` and `Codependent StateClass.quasiSteady`. A [`StateClass`](../Library/Consortium.lean#L71) is a pair of constraints `Trend.nondecreasing` ($\ge0$) or `Trend.constant` ($=0$) for the strain species and the mediators. The library proves the bound for every state class, which includes the variants with $\dot y\ge0$ and $\dot z\ge0$ and with equilibria. |
| $y_s$ | `fun i : StrainSpecies s => y i.1`, the concentrations of the species of strain `s`. |

The Lean bound is proved once for any network whose reactions satisfy the shape
conditions of `Consortium`: every reaction belongs to a strain through a unique strain
reactant with coefficient `1`, or involves no strain species. `MINPS.toConsortium` and
`MIN.toConsortium` establish these conditions for the MINs of the paper and for their
single-phenotype special case. The bound also requires that the free reactions deplete
the mediators (`FreeDepletion`); `MINPS.freeDepletion` and `MIN.freeDepletion` establish
this for the mediator decays.

## Verification

From the repository root (the directory containing `lakefile.toml`):

```sh
python3 verification/verify.py fast
```

This checks the links in this guide and the badges in the paper source, builds the
library and the tests with warnings as errors, audits the axioms of every theorem in
the entry files and of the main library endpoints, and runs the script tests. The
allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Lean checks the formal statements and proofs. Comparing their hypotheses and
conclusions with the paper remains part of reviewing the correspondence.

## Results of the long version

The Boolean abstraction of the long version is formalized in the same library, on the
same mass-action models. These results are not part of the brief announcement.

| Result | Lean declaration |
| --- | --- |
| Boolean co-dependence of a BIN forces strong connectivity | [`lemmaGraphSC`](../Boolean/BINProofs.lean#L76) |
| Boolean co-dependence of a BIN forces $m\ge n$ | [`main`](../Boolean/BINProofs.lean#L222) |
| Non-declining states of a MIN satisfy the Boolean clauses | [`soudnessBIN`](../Boolean/Soundness.lean#L47) |
| Boolean co-dependence of a BIN-RB forces strong connectivity | [`lemmaGraphSCRB`](../Boolean/BINRB.lean#L292) |
| Boolean co-dependence of a BIN-RB forces $m\ge n$ | [`mainRB`](../Boolean/BINRB.lean#L132) |
| ODE co-dependence does not imply Boolean co-dependence | [`transferCounterexample`](../Boolean/Transfer.lean#L172) |
| Flow lemma | [`exists_boundary_weights`](../Library/Kernel.lean#L153) |
