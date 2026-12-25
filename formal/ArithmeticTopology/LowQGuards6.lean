import ArithmeticTopology.LowQGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.LowQGuards
open PronicFixedCells PronicCentralCells LowQGuardCells

theorem q6_link0_lowerV_upperV : lowerV 6 q6c1 < upperV 6 q6c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link0_lowerV_upperS : lowerV 6 q6c1 < upperS 6 q6c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link0_lowerS_upperV : lowerS 6 q6c1 < upperV 6 q6c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link0_lowerS_upperS : lowerS 6 q6c1 < upperS 6 q6c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link1_lowerV_upperV : lowerV 6 q6c2 < upperV 6 q6c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link1_lowerV_upperS : lowerV 6 q6c2 < upperS 6 q6c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link1_lowerS_upperV : lowerS 6 q6c2 < upperV 6 q6c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link1_lowerS_upperS : lowerS 6 q6c2 < upperS 6 q6c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link2_lowerV_upperV : lowerV 6 q6c3 < upperV 6 q6c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link2_lowerV_upperS : lowerV 6 q6c3 < upperS 6 q6c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link2_lowerS_upperV : lowerS 6 q6c3 < upperV 6 q6c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link2_lowerS_upperS : lowerS 6 q6c3 < upperS 6 q6c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link3_lowerV_upperV : lowerV 6 q6c4 < upperV 6 q6c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link3_lowerV_upperS : lowerV 6 q6c4 < upperS 6 q6c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link3_lowerS_upperV : lowerS 6 q6c4 < upperV 6 q6c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link3_lowerS_upperS : lowerS 6 q6c4 < upperS 6 q6c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link4_lowerV_upperV : lowerV 6 q6c5 < upperV 6 q6c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link4_lowerV_upperS : lowerV 6 q6c5 < upperS 6 q6c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link4_lowerS_upperV : lowerS 6 q6c5 < upperV 6 q6c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link4_lowerS_upperS : lowerS 6 q6c5 < upperS 6 q6c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link5_lowerV_upperV : lowerV 6 q6c6 < upperV 6 q6c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link5_lowerV_upperS : lowerV 6 q6c6 < upperS 6 q6c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link5_lowerS_upperV : lowerS 6 q6c6 < upperV 6 q6c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link5_lowerS_upperS : lowerS 6 q6c6 < upperS 6 q6c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link6_lowerV_upperV : lowerV 6 q6c7 < upperV 6 q6c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link6_lowerV_upperS : lowerV 6 q6c7 < upperS 6 q6c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link6_lowerS_upperV : lowerS 6 q6c7 < upperV 6 q6c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link6_lowerS_upperS : lowerS 6 q6c7 < upperS 6 q6c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link7_lowerV_upperV : lowerV 6 q6c8 < upperV 6 q6c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link7_lowerV_upperS : lowerV 6 q6c8 < upperS 6 q6c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link7_lowerS_upperV : lowerS 6 q6c8 < upperV 6 q6c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link7_lowerS_upperS : lowerS 6 q6c8 < upperS 6 q6c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link8_lowerV_upperV : lowerV 6 q6c9 < upperV 6 q6c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link8_lowerV_upperS : lowerV 6 q6c9 < upperS 6 q6c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link8_lowerS_upperV : lowerS 6 q6c9 < upperV 6 q6c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link8_lowerS_upperS : lowerS 6 q6c9 < upperS 6 q6c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link9_lowerV_upperV : lowerV 6 q6c10 < upperV 6 q6c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link9_lowerV_upperS : lowerV 6 q6c10 < upperS 6 q6c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link9_lowerS_upperV : lowerS 6 q6c10 < upperV 6 q6c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link9_lowerS_upperS : lowerS 6 q6c10 < upperS 6 q6c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link10_lowerV_upperV : lowerV 6 q6c11 < upperV 6 q6c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link10_lowerV_upperS : lowerV 6 q6c11 < upperS 6 q6c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link10_lowerS_upperV : lowerS 6 q6c11 < upperV 6 q6c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link10_lowerS_upperS : lowerS 6 q6c11 < upperS 6 q6c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link11_lowerV_upperV : lowerV 6 q6c12 < upperV 6 q6c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link11_lowerV_upperS : lowerV 6 q6c12 < upperS 6 q6c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link11_lowerS_upperV : lowerS 6 q6c12 < upperV 6 q6c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link11_lowerS_upperS : lowerS 6 q6c12 < upperS 6 q6c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link12_lowerV_upperV : lowerV 6 q6c13 < upperV 6 q6c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link12_lowerV_upperS : lowerV 6 q6c13 < upperS 6 q6c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link12_lowerS_upperV : lowerS 6 q6c13 < upperV 6 q6c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link12_lowerS_upperS : lowerS 6 q6c13 < upperS 6 q6c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link13_lowerV_upperV : lowerV 6 q6c14 < upperV 6 q6c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link13_lowerV_upperS : lowerV 6 q6c14 < upperS 6 q6c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link13_lowerS_upperV : lowerS 6 q6c14 < upperV 6 q6c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link13_lowerS_upperS : lowerS 6 q6c14 < upperS 6 q6c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link14_lowerV_upperV : lowerV 6 q6c15 < upperV 6 q6c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link14_lowerV_upperS : lowerV 6 q6c15 < upperS 6 q6c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link14_lowerS_upperV : lowerS 6 q6c15 < upperV 6 q6c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link14_lowerS_upperS : lowerS 6 q6c15 < upperS 6 q6c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link15_lowerV_upperV : lowerV 6 q6c16 < upperV 6 q6c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link15_lowerV_upperS : lowerV 6 q6c16 < upperS 6 q6c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link15_lowerS_upperV : lowerS 6 q6c16 < upperV 6 q6c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link15_lowerS_upperS : lowerS 6 q6c16 < upperS 6 q6c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link16_lowerV_upperV : lowerV 6 q6c17 < upperV 6 q6c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link16_lowerV_upperS : lowerV 6 q6c17 < upperS 6 q6c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link16_lowerS_upperV : lowerS 6 q6c17 < upperV 6 q6c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link16_lowerS_upperS : lowerS 6 q6c17 < upperS 6 q6c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link17_lowerV_upperV : lowerV 6 q6c18 < upperV 6 q6c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link17_lowerV_upperS : lowerV 6 q6c18 < upperS 6 q6c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link17_lowerS_upperV : lowerS 6 q6c18 < upperV 6 q6c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link17_lowerS_upperS : lowerS 6 q6c18 < upperS 6 q6c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link18_lowerV_upperV : lowerV 6 q6c19 < upperV 6 q6c18 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link18_lowerV_upperS : lowerV 6 q6c19 < upperS 6 q6c18 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link18_lowerS_upperV : lowerS 6 q6c19 < upperV 6 q6c18 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link18_lowerS_upperS : lowerS 6 q6c19 < upperS 6 q6c18 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link19_lowerV_upperV : lowerV 6 q6c20 < upperV 6 q6c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link19_lowerV_upperS : lowerV 6 q6c20 < upperS 6 q6c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link19_lowerS_upperV : lowerS 6 q6c20 < upperV 6 q6c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_link19_lowerS_upperS : lowerS 6 q6c20 < upperS 6 q6c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_return_domain_upperV : (-2/3:ℝ)<upperV 6 q6c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

theorem q6_return_domain_upperS : (-2/3:ℝ)<upperS 6 q6c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]

end ArithmeticTopology.LowQGuards
#print axioms ArithmeticTopology.LowQGuards.q6_link0_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link0_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link0_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link0_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link1_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link1_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link1_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link1_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link2_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link2_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link2_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link2_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link3_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link3_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link3_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link3_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link4_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link4_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link4_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link4_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link5_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link5_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link5_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link5_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link6_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link6_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link6_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link6_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link7_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link7_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link7_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link7_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link8_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link8_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link8_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link8_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link9_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link9_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link9_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link9_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link10_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link10_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link10_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link10_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link11_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link11_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link11_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link11_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link12_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link12_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link12_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link12_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link13_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link13_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link13_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link13_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link14_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link14_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link14_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link14_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link15_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link15_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link15_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link15_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link16_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link16_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link16_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link16_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link17_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link17_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link17_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link17_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link18_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link18_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link18_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link18_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link19_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link19_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_link19_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_link19_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q6_return_domain_upperV
#print axioms ArithmeticTopology.LowQGuards.q6_return_domain_upperS
