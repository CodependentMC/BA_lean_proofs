module

public import CoCulture.Paper.Model
public import CoCulture.Paper.Linearity
public import CoCulture.Paper.MediatorBound
public import CoCulture.Paper.SupplyBound
public import CoCulture.Paper.CyclicExample
public import CoCulture.Paper.TwoStrainExample
public import CoCulture.Paper.MismatchExample

/-!
# Axiom audit of the paper entry files

Every theorem in `CoCulture/Paper/*.lean` appears below. The audit script accepts only
`propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms CoCulture.Paper.Model.drift_eq
#print axioms CoCulture.Paper.Model.reaction_eq
#print axioms CoCulture.Paper.Model.singlePhenotype_eq
#print axioms CoCulture.Paper.Model.singlePhenotype_drift
#print axioms CoCulture.Paper.Model.singlePhenotype_codependent_iff
#print axioms CoCulture.Paper.Model.isEquilibrium_iff
#print axioms CoCulture.Paper.Model.trend_holds_iff
#print axioms CoCulture.Paper.Model.stateClass_eq
#print axioms CoCulture.Paper.Model.inClass_iff
#print axioms CoCulture.Paper.Model.inClass_quasiSteady_iff
#print axioms CoCulture.Paper.Model.inClass_equilibrium_iff
#print axioms CoCulture.Paper.Model.present_iff
#print axioms CoCulture.Paper.Model.mixed_iff
#print axioms CoCulture.Paper.Model.codependent_iff
#print axioms CoCulture.Paper.Model.exchange_eq
#print axioms CoCulture.Paper.Linearity.drift_mediator
#print axioms CoCulture.Paper.Linearity.exchange_linear
#print axioms CoCulture.Paper.Linearity.strainDrift_linear
#print axioms CoCulture.Paper.MediatorBound.linearIndependent_exchange
#print axioms CoCulture.Paper.MediatorBound.card_le_card
#print axioms CoCulture.Paper.MediatorBound.linearIndependent_exchange_of_stateClass
#print axioms CoCulture.Paper.MediatorBound.card_le_card_of_stateClass
#print axioms CoCulture.Paper.SupplyBound.kernel_const
#print axioms CoCulture.Paper.SupplyBound.card_le_card_add_one
#print axioms CoCulture.Paper.CyclicExample.network_eq
#print axioms CoCulture.Paper.CyclicExample.dynamics
#print axioms CoCulture.Paper.CyclicExample.allAlive_quasiSteady
#print axioms CoCulture.Paper.CyclicExample.no_mixed_quasiSteady
#print axioms CoCulture.Paper.CyclicExample.codependent
#print axioms CoCulture.Paper.TwoStrainExample.network_eq
#print axioms CoCulture.Paper.TwoStrainExample.dynamics
#print axioms CoCulture.Paper.TwoStrainExample.allAlive_quasiSteady
#print axioms CoCulture.Paper.TwoStrainExample.no_mixed_quasiSteady
#print axioms CoCulture.Paper.TwoStrainExample.codependent
#print axioms CoCulture.Paper.MismatchExample.network_eq
#print axioms CoCulture.Paper.MismatchExample.dynamics
#print axioms CoCulture.Paper.MismatchExample.allAlive_quasiSteady
#print axioms CoCulture.Paper.MismatchExample.no_mixed_equilibrium
#print axioms CoCulture.Paper.MismatchExample.card_lt
#print axioms CoCulture.Paper.MismatchExample.singlePhenotype_mismatch
