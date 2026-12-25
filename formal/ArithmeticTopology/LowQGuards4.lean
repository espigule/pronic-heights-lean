import ArithmeticTopology.LowQGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.LowQGuards
open PronicFixedCells PronicCentralCells LowQGuardCells

theorem q4_link0_lowerV_upperV : lowerV 4 q4c1 < upperV 4 q4c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link0_lowerV_upperS : lowerV 4 q4c1 < upperS 4 q4c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link0_lowerS_upperV : lowerS 4 q4c1 < upperV 4 q4c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link0_lowerS_upperS : lowerS 4 q4c1 < upperS 4 q4c0 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link1_lowerV_upperV : lowerV 4 q4c2 < upperV 4 q4c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link1_lowerV_upperS : lowerV 4 q4c2 < upperS 4 q4c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link1_lowerS_upperV : lowerS 4 q4c2 < upperV 4 q4c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link1_lowerS_upperS : lowerS 4 q4c2 < upperS 4 q4c1 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link2_lowerV_upperV : lowerV 4 q4c3 < upperV 4 q4c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link2_lowerV_upperS : lowerV 4 q4c3 < upperS 4 q4c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link2_lowerS_upperV : lowerS 4 q4c3 < upperV 4 q4c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link2_lowerS_upperS : lowerS 4 q4c3 < upperS 4 q4c2 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link3_lowerV_upperV : lowerV 4 q4c4 < upperV 4 q4c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link3_lowerV_upperS : lowerV 4 q4c4 < upperS 4 q4c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link3_lowerS_upperV : lowerS 4 q4c4 < upperV 4 q4c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link3_lowerS_upperS : lowerS 4 q4c4 < upperS 4 q4c3 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link4_lowerV_upperV : lowerV 4 q4c5 < upperV 4 q4c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link4_lowerV_upperS : lowerV 4 q4c5 < upperS 4 q4c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link4_lowerS_upperV : lowerS 4 q4c5 < upperV 4 q4c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link4_lowerS_upperS : lowerS 4 q4c5 < upperS 4 q4c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link5_lowerV_upperV : lowerV 4 q4c6 < upperV 4 q4c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link5_lowerV_upperS : lowerV 4 q4c6 < upperS 4 q4c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link5_lowerS_upperV : lowerS 4 q4c6 < upperV 4 q4c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link5_lowerS_upperS : lowerS 4 q4c6 < upperS 4 q4c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link6_lowerV_upperV : lowerV 4 q4c7 < upperV 4 q4c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link6_lowerV_upperS : lowerV 4 q4c7 < upperS 4 q4c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link6_lowerS_upperV : lowerS 4 q4c7 < upperV 4 q4c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link6_lowerS_upperS : lowerS 4 q4c7 < upperS 4 q4c6 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link7_lowerV_upperV : lowerV 4 q4c8 < upperV 4 q4c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link7_lowerV_upperS : lowerV 4 q4c8 < upperS 4 q4c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link7_lowerS_upperV : lowerS 4 q4c8 < upperV 4 q4c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link7_lowerS_upperS : lowerS 4 q4c8 < upperS 4 q4c7 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link8_lowerV_upperV : lowerV 4 q4c9 < upperV 4 q4c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link8_lowerV_upperS : lowerV 4 q4c9 < upperS 4 q4c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link8_lowerS_upperV : lowerS 4 q4c9 < upperV 4 q4c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link8_lowerS_upperS : lowerS 4 q4c9 < upperS 4 q4c8 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link9_lowerV_upperV : lowerV 4 q4c10 < upperV 4 q4c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link9_lowerV_upperS : lowerV 4 q4c10 < upperS 4 q4c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link9_lowerS_upperV : lowerS 4 q4c10 < upperV 4 q4c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link9_lowerS_upperS : lowerS 4 q4c10 < upperS 4 q4c9 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link10_lowerV_upperV : lowerV 4 q4c11 < upperV 4 q4c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link10_lowerV_upperS : lowerV 4 q4c11 < upperS 4 q4c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link10_lowerS_upperV : lowerS 4 q4c11 < upperV 4 q4c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link10_lowerS_upperS : lowerS 4 q4c11 < upperS 4 q4c10 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link11_lowerV_upperV : lowerV 4 q4c12 < upperV 4 q4c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link11_lowerV_upperS : lowerV 4 q4c12 < upperS 4 q4c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link11_lowerS_upperV : lowerS 4 q4c12 < upperV 4 q4c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link11_lowerS_upperS : lowerS 4 q4c12 < upperS 4 q4c11 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link12_lowerV_upperV : lowerV 4 q4c13 < upperV 4 q4c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link12_lowerV_upperS : lowerV 4 q4c13 < upperS 4 q4c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link12_lowerS_upperV : lowerS 4 q4c13 < upperV 4 q4c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link12_lowerS_upperS : lowerS 4 q4c13 < upperS 4 q4c12 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link13_lowerV_upperV : lowerV 4 q4c14 < upperV 4 q4c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link13_lowerV_upperS : lowerV 4 q4c14 < upperS 4 q4c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link13_lowerS_upperV : lowerS 4 q4c14 < upperV 4 q4c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link13_lowerS_upperS : lowerS 4 q4c14 < upperS 4 q4c13 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link14_lowerV_upperV : lowerV 4 q4c15 < upperV 4 q4c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link14_lowerV_upperS : lowerV 4 q4c15 < upperS 4 q4c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link14_lowerS_upperV : lowerS 4 q4c15 < upperV 4 q4c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link14_lowerS_upperS : lowerS 4 q4c15 < upperS 4 q4c14 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link15_lowerV_upperV : lowerV 4 q4c16 < upperV 4 q4c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link15_lowerV_upperS : lowerV 4 q4c16 < upperS 4 q4c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link15_lowerS_upperV : lowerS 4 q4c16 < upperV 4 q4c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link15_lowerS_upperS : lowerS 4 q4c16 < upperS 4 q4c15 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link16_lowerV_upperV : lowerV 4 q4c17 < upperV 4 q4c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link16_lowerV_upperS : lowerV 4 q4c17 < upperS 4 q4c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link16_lowerS_upperV : lowerS 4 q4c17 < upperV 4 q4c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link16_lowerS_upperS : lowerS 4 q4c17 < upperS 4 q4c16 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link17_lowerV_upperV : lowerV 4 q4c18 < upperV 4 q4c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link17_lowerV_upperS : lowerV 4 q4c18 < upperS 4 q4c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link17_lowerS_upperV : lowerS 4 q4c18 < upperV 4 q4c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link17_lowerS_upperS : lowerS 4 q4c18 < upperS 4 q4c17 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link18_lowerV_upperV : lowerV 4 q4c19 < upperV 4 q4c18 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link18_lowerV_upperS : lowerV 4 q4c19 < upperS 4 q4c18 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link18_lowerS_upperV : lowerS 4 q4c19 < upperV 4 q4c18 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link18_lowerS_upperS : lowerS 4 q4c19 < upperS 4 q4c18 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link19_lowerV_upperV : lowerV 4 q4c20 < upperV 4 q4c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link19_lowerV_upperS : lowerV 4 q4c20 < upperS 4 q4c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link19_lowerS_upperV : lowerS 4 q4c20 < upperV 4 q4c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_link19_lowerS_upperS : lowerS 4 q4c20 < upperS 4 q4c19 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_return_domain_upperV : (-2/3:ℝ)<upperV 4 q4c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

theorem q4_return_domain_upperS : (-2/3:ℝ)<upperS 4 q4c4 := by
  norm_num [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,evolve,traceStep,baseP,U,W,R,inverseIter,inverseB,variableW,variableU,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]

end ArithmeticTopology.LowQGuards
#print axioms ArithmeticTopology.LowQGuards.q4_link0_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link0_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link0_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link0_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link1_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link1_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link1_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link1_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link2_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link2_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link2_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link2_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link3_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link3_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link3_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link3_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link4_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link4_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link4_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link4_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link5_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link5_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link5_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link5_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link6_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link6_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link6_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link6_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link7_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link7_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link7_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link7_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link8_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link8_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link8_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link8_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link9_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link9_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link9_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link9_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link10_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link10_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link10_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link10_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link11_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link11_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link11_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link11_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link12_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link12_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link12_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link12_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link13_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link13_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link13_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link13_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link14_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link14_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link14_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link14_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link15_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link15_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link15_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link15_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link16_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link16_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link16_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link16_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link17_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link17_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link17_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link17_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link18_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link18_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link18_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link18_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link19_lowerV_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link19_lowerV_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_link19_lowerS_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_link19_lowerS_upperS
#print axioms ArithmeticTopology.LowQGuards.q4_return_domain_upperV
#print axioms ArithmeticTopology.LowQGuards.q4_return_domain_upperS
