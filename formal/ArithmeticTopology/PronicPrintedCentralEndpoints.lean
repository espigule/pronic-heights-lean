import ArithmeticTopology.LowQGuardCells

noncomputable section
namespace ArithmeticTopology.PronicPrintedCentralEndpoints
open PronicFixedCells LowQGuardCells

/-- The final P-based cell printed in supplementary table S2 contains zero. -/
theorem q5_printed_lowerV : lowerV 5 q5c13<0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,
    PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,
    PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c13]

/-- The final P-based cell printed in supplementary table S2 contains zero. -/
theorem q5_printed_lowerS : lowerS 5 q5c13<0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,
    PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,
    PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c13]

/-- The final P-based cell printed in supplementary table S2 contains zero. -/
theorem q5_printed_upperV : 0<upperV 5 q5c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,
    PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,
    PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c13]

/-- The final P-based cell printed in supplementary table S2 contains zero. -/
theorem q5_printed_upperS : 0<upperS 5 q5c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,
    PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,
    PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q5c13]

/-- The final P-based cell printed in supplementary table S3 contains zero. -/
theorem q6_printed_lowerV : lowerV 6 q6c15<0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,
    PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,
    PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c15]

/-- The final P-based cell printed in supplementary table S3 contains zero. -/
theorem q6_printed_lowerS : lowerS 6 q6c15<0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,
    PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,
    PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c15]

/-- The final P-based cell printed in supplementary table S3 contains zero. -/
theorem q6_printed_upperV : 0<upperV 6 q6c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,
    PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,
    PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c15]

/-- The final P-based cell printed in supplementary table S3 contains zero. -/
theorem q6_printed_upperS : 0<upperS 6 q6c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,
    PronicCentralCells.evolve,PronicCentralCells.traceStep,PronicCentralCells.baseP,
    PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c15]

end ArithmeticTopology.PronicPrintedCentralEndpoints
#print axioms ArithmeticTopology.PronicPrintedCentralEndpoints.q5_printed_lowerV
#print axioms ArithmeticTopology.PronicPrintedCentralEndpoints.q5_printed_lowerS
#print axioms ArithmeticTopology.PronicPrintedCentralEndpoints.q5_printed_upperV
#print axioms ArithmeticTopology.PronicPrintedCentralEndpoints.q5_printed_upperS
#print axioms ArithmeticTopology.PronicPrintedCentralEndpoints.q6_printed_lowerV
#print axioms ArithmeticTopology.PronicPrintedCentralEndpoints.q6_printed_lowerS
#print axioms ArithmeticTopology.PronicPrintedCentralEndpoints.q6_printed_upperV
#print axioms ArithmeticTopology.PronicPrintedCentralEndpoints.q6_printed_upperS
