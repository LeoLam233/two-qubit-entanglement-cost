import EC2

/- Further readback of the definitions underlying the public API. -/
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 140

#print Matrix.PosSemidef
#print Matrix.IsHermitian
#print Matrix.traceLeft
#print Matrix.traceRight
#print HermitianMat.traceLeft
#print HermitianMat.traceRight
#print MState.spectrum
#print Hₛ
#print H₁
#print Real.negMulLog
#print Real.binEntropy
#print Ket.MES
#print Ket.PhaseEquiv
#print KetUpToPhase
#print KetUpToPhase.mk
#print KetUpToPhase.lift
#print Prob
#print ProbDistribution.expect_val
#print Ensemble.toMEnsemble
#print Ensemble.pure_average
#print Ensemble.pure_average_NNReal
#print convex_roof_ENNReal
#check @convex_roof_ne_top
#print axioms convex_roof_ne_top
#print EC2.ketOfMatrix
#print EC2.coefficientMatrix
#print EC2.Pauli.observable
#print EC2.ConcurrenceGeometry.Vec3
#print EC2.ConcurrenceGeometry.dot3
#print EC2.ConcurrenceGeometry.sqLength
#print EC2.ConcurrenceReduction.signCoordinates
#print EC2.ConcurrenceReduction.sliceEqualities
#print EC2.ConcurrenceReduction.fixedSlice
#print EC2.ConcurrenceReduction.sliceWitness
#print EC2.Operational.Output
#print EC2.Operational.outer
#print EC2.Operational.mesCoeff
#print EC2.Operational.survive
#print EC2.Operational.discarded
#print EC2.Operational.averageNats
#print EC2.Operational.dispersion
#print EC2.Operational.errorMass
