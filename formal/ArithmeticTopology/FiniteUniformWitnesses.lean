import ArithmeticTopology.ParameterPersistence

noncomputable section
namespace ArithmeticTopology.FiniteUniformWitnesses

/-- The exact word gives an actual interior core point at height 22²−2. -/
theorem q22_mem_interior : (766863479/34073600 : ℂ) ∈ interior (coreClosure 482) := by
  let ds : List {d : ℤ // |d| ≤ (482 : ℤ)} := [⟨44,by norm_num⟩, ⟨-462,by norm_num⟩, ⟨-467,by norm_num⟩, ⟨-482,by norm_num⟩, ⟨-482,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 766863479/34073600) (by norm_num) 482 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 23²−2. -/
theorem q23_mem_interior : (915134579/38934400 : ℂ) ∈ interior (coreClosure 527) := by
  let ds : List {d : ℤ // |d| ≤ (527 : ℤ)} := [⟨46,by norm_num⟩, ⟨-506,by norm_num⟩, ⟨-512,by norm_num⟩, ⟨-526,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 915134579/38934400) (by norm_num) 527 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 24²−2. -/
theorem q24_mem_interior : (5420062321/221184000 : ℂ) ∈ interior (coreClosure 574) := by
  let ds : List {d : ℤ // |d| ≤ (574 : ℤ)} := [⟨48,by norm_num⟩, ⟨-552,by norm_num⟩, ⟨-558,by norm_num⟩, ⟨-573,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 5420062321/221184000) (by norm_num) 574 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 25²−2. -/
theorem q25_mem_interior : (637623613/25000000 : ℂ) ∈ interior (coreClosure 623) := by
  let ds : List {d : ℤ // |d| ≤ (623 : ℤ)} := [⟨50,by norm_num⟩, ⟨-600,by norm_num⟩, ⟨-606,by norm_num⟩, ⟨-622,by norm_num⟩, ⟨-502,by norm_num⟩, ⟨622,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 637623613/25000000) (by norm_num) 623 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 26²−2. -/
theorem q26_mem_interior : (745366861/28121600 : ℂ) ∈ interior (coreClosure 674) := by
  let ds : List {d : ℤ // |d| ≤ (674 : ℤ)} := [⟨52,by norm_num⟩, ⟨-650,by norm_num⟩, ⟨-656,by norm_num⟩, ⟨-673,by norm_num⟩, ⟨-673,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 745366861/28121600) (by norm_num) 674 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 27²−2. -/
theorem q27_mem_interior : (34647061/1259712 : ℂ) ∈ interior (coreClosure 727) := by
  let ds : List {d : ℤ // |d| ≤ (727 : ℤ)} := [⟨54,by norm_num⟩, ⟨-702,by norm_num⟩, ⟨-709,by norm_num⟩, ⟨-726,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 34647061/1259712) (by norm_num) 727 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 28²−2. -/
theorem q28_mem_interior : (10011669009/351232000 : ℂ) ∈ interior (coreClosure 782) := by
  let ds : List {d : ℤ // |d| ≤ (782 : ℤ)} := [⟨56,by norm_num⟩, ⟨-756,by norm_num⟩, ⟨-763,by norm_num⟩, ⟨-767,by norm_num⟩, ⟨-781,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 10011669009/351232000) (by norm_num) 782 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 29²−2. -/
theorem q29_mem_interior : (23026552007/780448000 : ℂ) ∈ interior (coreClosure 839) := by
  let ds : List {d : ℤ // |d| ≤ (839 : ℤ)} := [⟨58,by norm_num⟩, ⟨-812,by norm_num⟩, ⟨-819,by norm_num⟩, ⟨-838,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 23026552007/780448000) (by norm_num) 839 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 30²−2. -/
theorem q30_mem_interior : (1317790111/43200000 : ℂ) ∈ interior (coreClosure 898) := by
  let ds : List {d : ℤ // |d| ≤ (898 : ℤ)} := [⟨60,by norm_num⟩, ⟨-870,by norm_num⟩, ⟨-877,by norm_num⟩, ⟨-897,by norm_num⟩, ⟨-897,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 1317790111/43200000) (by norm_num) 898 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 31²−2. -/
theorem q31_mem_interior : (6006534967/190662400 : ℂ) ∈ interior (coreClosure 959) := by
  let ds : List {d : ℤ // |d| ≤ (959 : ℤ)} := [⟨62,by norm_num⟩, ⟨-930,by norm_num⟩, ⟨-938,by norm_num⟩, ⟨-958,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 6006534967/190662400) (by norm_num) 959 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 32²−2. -/
theorem q32_mem_interior : (170412709/5242880 : ℂ) ∈ interior (coreClosure 1022) := by
  let ds : List {d : ℤ // |d| ≤ (1022 : ℤ)} := [⟨64,by norm_num⟩, ⟨-992,by norm_num⟩, ⟨-1000,by norm_num⟩, ⟨-1021,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 170412709/5242880) (by norm_num) 1022 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 33²−2. -/
theorem q33_mem_interior : (38528784197/1149984000 : ℂ) ∈ interior (coreClosure 1087) := by
  let ds : List {d : ℤ // |d| ≤ (1087 : ℤ)} := [⟨66,by norm_num⟩, ⟨-1056,by norm_num⟩, ⟨-1064,by norm_num⟩, ⟨-1086,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 38528784197/1149984000) (by norm_num) 1087 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 34²−2. -/
theorem q34_mem_interior : (2169823969/62886400 : ℂ) ∈ interior (coreClosure 1154) := by
  let ds : List {d : ℤ // |d| ≤ (1154 : ℤ)} := [⟨68,by norm_num⟩, ⟨-1122,by norm_num⟩, ⟨-1130,by norm_num⟩, ⟨-1153,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 2169823969/62886400) (by norm_num) 1154 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 35²−2. -/
theorem q35_mem_interior : (9742066267/274400000 : ℂ) ∈ interior (coreClosure 1223) := by
  let ds : List {d : ℤ // |d| ≤ (1223 : ℤ)} := [⟨70,by norm_num⟩, ⟨-1190,by norm_num⟩, ⟨-1199,by norm_num⟩, ⟨-1222,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 9742066267/274400000) (by norm_num) 1223 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 36²−2. -/
theorem q36_mem_interior : (2724953891/74649600 : ℂ) ∈ interior (coreClosure 1294) := by
  let ds : List {d : ℤ // |d| ≤ (1294 : ℤ)} := [⟨72,by norm_num⟩, ⟨-1260,by norm_num⟩, ⟨-1269,by norm_num⟩, ⟨-1293,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 2724953891/74649600) (by norm_num) 1294 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 37²−2. -/
theorem q37_mem_interior : (6078903231/162089600 : ℂ) ∈ interior (coreClosure 1367) := by
  let ds : List {d : ℤ // |d| ≤ (1367 : ℤ)} := [⟨74,by norm_num⟩, ⟨-1332,by norm_num⟩, ⟨-1341,by norm_num⟩, ⟨-1366,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 6078903231/162089600) (by norm_num) 1367 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 38²−2. -/
theorem q38_mem_interior : (845104297/21948800 : ℂ) ∈ interior (coreClosure 1442) := by
  let ds : List {d : ℤ // |d| ≤ (1442 : ℤ)} := [⟨76,by norm_num⟩, ⟨-1406,by norm_num⟩, ⟨-1415,by norm_num⟩, ⟨-1441,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 845104297/21948800) (by norm_num) 1442 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact word gives an actual interior core point at height 39²−2. -/
theorem q39_mem_interior : (7498465943/189820800 : ℂ) ∈ interior (coreClosure 1519) := by
  let ds : List {d : ℤ // |d| ≤ (1519 : ℤ)} := [⟨78,by norm_num⟩, ⟨-1482,by norm_num⟩, ⟨-1492,by norm_num⟩, ⟨-1518,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 7498465943/189820800) (by norm_num) 1519 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

end ArithmeticTopology.FiniteUniformWitnesses
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q22_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q23_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q24_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q25_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q26_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q27_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q28_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q29_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q30_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q31_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q32_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q33_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q34_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q35_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q36_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q37_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q38_mem_interior
#print axioms ArithmeticTopology.FiniteUniformWitnesses.q39_mem_interior
