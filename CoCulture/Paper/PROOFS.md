# Proof locations

[Return to the paper guide](README.md).

Each row pairs a declaration in a paper entry file with the source location of the
definition or proof it uses. The full types in the entry files are the place to check
hypotheses and conclusions; the source locations are the place to read the proofs.

## The model

Paper statements of Section 2 unfold to these definitions. Each entry is proved by `rfl` or `Iff.rfl`, except the identification of the class `equilibrium` with the equilibria, which unfolds both definitions, and the identification of a strain with its single phenotype. For the latter, `MIN.toMINPS` maps every reaction of a Lean `MIN` to a reaction of a `MINPS` with the same reactants, products, and rate constant, after relabeling `s` as `⟨s, ()⟩`; its other reactions have rate constant `0` (`CRN.drift_embed`). A relabeling that keeps the strains and the vector field keeps state classes, all-alive and mixed configurations, and co-dependence (`Relabeling.codependent_iff`).

| Statement | Definition or proof |
| --- | --- |
| [`drift_eq`](Model.lean#L65) | [`CRN.drift`](../Library/MassAction.lean#L60) |
| [`reaction_eq`](Model.lean#L72) | [`MINPS.reaction`](../Models/MINPS.lean#L102) |
| [`singlePhenotype_eq`](Model.lean#L93) | [`MIN.toMINPS`](../Models/SinglePhenotype.lean#L35) |
| [`singlePhenotype_drift`](Model.lean#L107) | [`MIN.drift_toMINPS`](../Models/SinglePhenotype.lean#L63) using [`CRN.drift_embed`](../Library/Relabel.lean#L25) |
| [`singlePhenotype_codependent_iff`](Model.lean#L114) | [`MIN.codependent_toMINPS_iff`](../Models/SinglePhenotype.lean#L93) using [`Consortium.Relabeling.codependent_iff`](../Library/Relabel.lean#L136) |
| [`isEquilibrium_iff`](Model.lean#L121) | [`CRN.IsEquilibrium`](../Library/MassAction.lean#L68) |
| [`trend_holds_iff`](Model.lean#L126) | [`Trend.Holds`](../Library/Consortium.lean#L45) |
| [`stateClass_eq`](Model.lean#L131) | [`StateClass`](../Library/Consortium.lean#L71), [`StateClass.nonDeclining`](../Library/Consortium.lean#L80), [`StateClass.equilibrium`](../Library/Consortium.lean#L83), and [`StateClass.quasiSteady`](../Library/Consortium.lean#L87) |
| [`inClass_iff`](Model.lean#L139) | [`Consortium.InClass`](../Library/Consortium.lean#L140) |
| [`inClass_quasiSteady_iff`](Model.lean#L147) | [`Consortium.InClass`](../Library/Consortium.lean#L140) and [`StateClass.quasiSteady`](../Library/Consortium.lean#L87) |
| [`inClass_equilibrium_iff`](Model.lean#L154) | [`Consortium.inClass_equilibrium_iff`](../Library/Consortium.lean#L337) |
| [`present_iff`](Model.lean#L160) | [`Consortium.Present`](../Library/Consortium.lean#L114) |
| [`mixed_iff`](Model.lean#L165) | [`Consortium.Mixed`](../Library/Consortium.lean#L126) |
| [`codependent_iff`](Model.lean#L171) | [`Consortium.Codependent`](../Library/Consortium.lean#L145) |
| [`exchange_eq`](Model.lean#L179) | [`Consortium.exchange`](../Library/Consortium.lean#L159) and [`Consortium.ownedDrift`](../Library/Consortium.lean#L155) |

## Linearity in the strains

Every reaction of a strain has that strain's species as its only strain reactant, with coefficient 1, so its flux is that concentration times a monomial in the mediators (`monomial_of_source`). Summing over the reactions of `s` gives a linear map (`ownedDrift_elim`). The mediator equation splits the vector field into the owned parts and the free reactions, which are the mediator decays.

| Statement | Definition or proof |
| --- | --- |
| [`drift_mediator`](Linearity.lean#L36) | [`MINPS.drift_chemical`](../Models/MINPS.lean#L236) using [`Consortium.drift_eq_ownedDrift_add_freeDrift`](../Library/Consortium.lean#L248) and [`MINPS.freeDrift_chemical`](../Models/MINPS.lean#L229) |
| [`exchange_linear`](Linearity.lean#L42) | [`Consortium.exchange_linear`](../Library/Consortium.lean#L389) using [`Consortium.ownedDrift_elim`](../Library/Consortium.lean#L373) |
| [`strainDrift_linear`](Linearity.lean#L49) | [`Consortium.strainDrift_linear`](../Library/Consortium.lean#L399) using [`Consortium.drift_inl_eq_ownedDrift`](../Library/Consortium.lean#L287) |

## The lower bound on the number of mediators

A non-constant vector `d` orthogonal to the exchange vectors at an all-alive state in `C` gives nonnegative weights `1 + t * d` with a zero and a positive entry (`exists_boundary_scale_of_ne`). Rescaling multiplies strain derivatives by the weights (`drift_rescale_inl`) and leaves mediator derivatives unchanged (`drift_rescale_inr`), so the rescaled state is a mixed state in `C` (`exists_mixed_of_orthogonal`). The paper takes `C` to be the quasi-steady states. Hence every orthogonal vector is constant (`orthogonal_const`). If the exchange vectors summed to zero, the mediators would follow the free reactions alone, so all mediators would be absent (`FreeDepletion`). No strain decreases an absent mediator (`exchange_nonneg_of_eq_zero`), so all exchange vectors would vanish, and the indicator of one strain would be a non-constant orthogonal vector (`exists_sum_exchange_ne_zero`).

| Statement | Definition or proof |
| --- | --- |
| [`linearIndependent_exchange`](MediatorBound.lean#L46) | [`Consortium.linearIndependent_exchange`](../Library/Bounds.lean#L103) and [`MINPS.freeDepletion`](../Models/MINPS.lean#L244) |
| [`card_le_card`](MediatorBound.lean#L53) | [`Consortium.card_le_card_of_codependent`](../Library/Bounds.lean#L118) and [`MINPS.freeDepletion`](../Models/MINPS.lean#L244) |
| [`linearIndependent_exchange_of_stateClass`](MediatorBound.lean#L59) | [`Consortium.linearIndependent_exchange`](../Library/Bounds.lean#L103) and [`MINPS.freeDepletion`](../Models/MINPS.lean#L244) |
| [`card_le_card_of_stateClass`](MediatorBound.lean#L66) | [`Consortium.card_le_card_of_codependent`](../Library/Bounds.lean#L118) and [`MINPS.freeDepletion`](../Models/MINPS.lean#L244) |

## The bound with an external supply

The first part of the proof of the lower bound does not use the free reactions: every vector orthogonal to the exchange vectors is constant (`orthogonal_const`). With more than `m + 1` strains, the vectors `(1, e_s(c))` are linearly dependent, which gives a nonzero orthogonal vector with zero sum (`exists_kernel_of_card_add_one_lt`). Being constant with zero sum, this vector vanishes, a contradiction.

| Statement | Definition or proof |
| --- | --- |
| [`kernel_const`](SupplyBound.lean#L35) | [`Consortium.orthogonal_const`](../Library/Bounds.lean#L73) |
| [`card_le_card_add_one`](SupplyBound.lean#L41) | [`Consortium.card_le_card_add_one_of_codependent`](../Library/Bounds.lean#L125) using [`exists_kernel_of_card_add_one_lt`](../Library/Kernel.lean#L90) |

## A cyclic co-dependent MIN for every n

Strain `k` produces `p_{k+1}` and consumes `p_k` (`exchange_eq`). In a non-declining state, the absence of `s_k` forces the absence of `s_{k+1}` (`absent_succ`), and going around the cycle forces the absence of every strain (`absent_all`). Co-dependence then follows as for the two-strain example.

| Statement | Definition or proof |
| --- | --- |
| [`network_eq`](CyclicExample.lean#L39) | [`Cyclic.network`](../Models/Cyclic.lean#L32) |
| [`dynamics`](CyclicExample.lean#L48) | [`Cyclic.drift_strain`](../Models/Cyclic.lean#L86) and [`Cyclic.drift_chemical`](../Models/Cyclic.lean#L92) |
| [`allAlive_quasiSteady`](CyclicExample.lean#L55) | [`Cyclic.isEquilibrium_half`](../Models/Cyclic.lean#L105) and [`Cyclic.allAlive_half`](../Models/Cyclic.lean#L113) using [`Consortium.inClass_of_isEquilibrium`](../Library/Consortium.lean#L330) |
| [`no_mixed_quasiSteady`](CyclicExample.lean#L62) | [`Cyclic.not_mixed`](../Models/Cyclic.lean#L143) using [`Cyclic.absent_all`](../Models/Cyclic.lean#L132) and [`Consortium.InClass.isNonDeclining`](../Library/Consortium.lean#L323) |
| [`codependent`](CyclicExample.lean#L68) | [`Cyclic.codependent`](../Models/Cyclic.lean#L153) using [`Consortium.codependent_of_equilibrium`](../Library/Consortium.lean#L345) and [`MIN.codependent_toMINPS_iff`](../Models/SinglePhenotype.lean#L93) |

## A co-dependent MIN with two strains and two mediators

The dynamics follows from the general MIN formulas. Adding the two derivatives of strain `k` and mediator `k` gives `y_{1-k} - z_k` (`drift_balance`), which forces a lone strain to vanish (`absent_of_absent`). Every equilibrium is quasi-steady (`inClass_of_isEquilibrium`), and every quasi-steady state is non-declining (`InClass.isNonDeclining`), which gives co-dependence for quasi-steady states, and in fact for every state class.

| Statement | Definition or proof |
| --- | --- |
| [`network_eq`](TwoStrainExample.lean#L37) | [`TwoStrain.network`](../Models/TwoStrain.lean#L28) |
| [`dynamics`](TwoStrainExample.lean#L46) | [`TwoStrain.drift_strain`](../Models/TwoStrain.lean#L55) and [`TwoStrain.drift_chemical`](../Models/TwoStrain.lean#L61) |
| [`allAlive_quasiSteady`](TwoStrainExample.lean#L53) | [`TwoStrain.isEquilibrium_half`](../Models/TwoStrain.lean#L78) and [`TwoStrain.allAlive_half`](../Models/TwoStrain.lean#L86) using [`Consortium.inClass_of_isEquilibrium`](../Library/Consortium.lean#L330) |
| [`no_mixed_quasiSteady`](TwoStrainExample.lean#L60) | [`TwoStrain.ndsCodependent`](../Models/TwoStrain.lean#L102) and [`Consortium.InClass.isNonDeclining`](../Library/Consortium.lean#L323) |
| [`codependent`](TwoStrainExample.lean#L66) | [`TwoStrain.codependent`](../Models/TwoStrain.lean#L115) using [`Consortium.codependent_of_equilibrium`](../Library/Consortium.lean#L345) and [`MIN.codependent_toMINPS_iff`](../Models/SinglePhenotype.lean#L93) |

## Mismatched state classes

Without mediators, the growth rate constant `2` and the decay rate constant `1` give `ẏ_k = y_k`. Every configuration is therefore quasi-steady, since there are no mediators, and an equilibrium has `y = 0`.

| Statement | Definition or proof |
| --- | --- |
| [`network_eq`](MismatchExample.lean#L35) | [`Autonomous.network`](../Models/Autonomous.lean#L21) |
| [`dynamics`](MismatchExample.lean#L43) | [`Autonomous.drift_strain`](../Models/Autonomous.lean#L33) |
| [`allAlive_quasiSteady`](MismatchExample.lean#L48) | [`Autonomous.inClass_quasiSteady_one`](../Models/Autonomous.lean#L45) and [`Autonomous.allAlive_one`](../Models/Autonomous.lean#L50) |
| [`no_mixed_equilibrium`](MismatchExample.lean#L54) | [`Autonomous.not_mixed_of_isEquilibrium`](../Models/Autonomous.lean#L54) |
| [`card_lt`](MismatchExample.lean#L60) | `Fintype.card_empty` and `Fintype.card_fin` (Mathlib) |
| [`singlePhenotype_mismatch`](MismatchExample.lean#L65) | [`MIN.relabeling_toMINPS`](../Models/SinglePhenotype.lean#L88) and [`Consortium.Relabeling.exists_allAlive_iff`](../Library/Relabel.lean#L115) and [`Consortium.Relabeling.forall_not_mixed_iff`](../Library/Relabel.lean#L125) |
