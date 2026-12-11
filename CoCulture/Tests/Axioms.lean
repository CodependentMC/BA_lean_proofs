module

public import CoCulture
public import CoCulture.Tests.Regression

/-!
# Axiom audit of the library, models, and Boolean development

The audit script accepts only `propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms CoCulture.Consortium.drift_rescale_inl
#print axioms CoCulture.Consortium.drift_rescale_inr
#print axioms CoCulture.Consortium.exchange_linear
#print axioms CoCulture.Consortium.strainDrift_linear
#print axioms CoCulture.Consortium.exists_mixed_of_orthogonal
#print axioms CoCulture.Consortium.linearIndependent_exchange
#print axioms CoCulture.Consortium.card_le_card_of_codependent
#print axioms CoCulture.Consortium.card_le_card_add_one_of_codependent
#print axioms CoCulture.Consortium.codependent_of_equilibrium
#print axioms CoCulture.exists_boundary_scale_of_ne
#print axioms CoCulture.exists_boundary_weights
#print axioms CoCulture.MIN.drift_strain
#print axioms CoCulture.MIN.exchange_eq
#print axioms CoCulture.MIN.drift_chemical
#print axioms CoCulture.MINPS.drift_chemical
#print axioms CoCulture.MIN.freeDepletion
#print axioms CoCulture.CRN.drift_embed
#print axioms CoCulture.Consortium.Relabeling.codependent_iff
#print axioms CoCulture.MIN.drift_toMINPS
#print axioms CoCulture.MIN.codependent_toMINPS_iff
#print axioms CoCulture.MINPS.freeDepletion
#print axioms CoCulture.MINPS.mediatorBound_of_equilibrium
#print axioms CoCulture.MINPS.mediatorBound_of_nonDeclining
#print axioms CoCulture.Cyclic.codependent
#print axioms CoCulture.TwoStrain.ndsCodependent
#print axioms CoCulture.TwoStrain.codependent
#print axioms CoCulture.Autonomous.not_mixed_of_isEquilibrium
#print axioms CoCulture.MIN.soudnessBIN
#print axioms CoCulture.lemmaGraphSC
#print axioms CoCulture.main
#print axioms CoCulture.lemmaGraphSCRB
#print axioms CoCulture.mainRB
#print axioms CoCulture.Transfer.transferCounterexample
#print axioms CoCulture.Transfer.not_boolCodep
#print axioms CoCulture.Tests.Regression.two_le_card_needed
