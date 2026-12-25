import ArithmeticTopology.ParameterPersistence

noncomputable section
namespace ArithmeticTopology.BoundedSeparatorWitnesses

/-- The exact bounded word realizes the actual interior witness for B01. -/
theorem b01_mem_interior : (549/100 : ℂ) ∈ interior (coreClosure 23) := by
  let ds : List {d : ℤ // |d| ≤ (23 : ℤ)} := [⟨10,by norm_num⟩, ⟨-20,by norm_num⟩, ⟨-23,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 549/100) (by norm_num) 23 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B02. -/
theorem b02_mem_interior : (1381/250 : ℂ) ∈ interior (coreClosure 24) := by
  let ds : List {d : ℤ // |d| ≤ (24 : ℤ)} := [⟨10,by norm_num⟩, ⟨-20,by norm_num⟩, ⟨-21,by norm_num⟩, ⟨-24,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 1381/250) (by norm_num) 24 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B03. -/
theorem b03_mem_interior : (162/25 : ℂ) ∈ interior (coreClosure 34) := by
  let ds : List {d : ℤ // |d| ≤ (34 : ℤ)} := [⟨12,by norm_num⟩, ⟨-30,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 162/25) (by norm_num) 34 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B04. -/
theorem b04_mem_interior : (1631/250 : ℂ) ∈ interior (coreClosure 36) := by
  let ds : List {d : ℤ // |d| ≤ (36 : ℤ)} := [⟨12,by norm_num⟩, ⟨-30,by norm_num⟩, ⟨-31,by norm_num⟩, ⟨-36,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 1631/250) (by norm_num) 36 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B05. -/
theorem b05_mem_interior : (749/100 : ℂ) ∈ interior (coreClosure 47) := by
  let ds : List {d : ℤ // |d| ≤ (47 : ℤ)} := [⟨14,by norm_num⟩, ⟨-42,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 749/100) (by norm_num) 47 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B06. -/
theorem b06_mem_interior : (34865021/4096000 : ℂ) ∈ interior (coreClosure 62) := by
  let ds : List {d : ℤ // |d| ≤ (62 : ℤ)} := [⟨16,by norm_num⟩, ⟨-56,by norm_num⟩, ⟨-58,by norm_num⟩, ⟨-62,by norm_num⟩, ⟨-50,by norm_num⟩, ⟨60,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 34865021/4096000) (by norm_num) 62 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B07. -/
theorem b07_mem_interior : (18494347/1944000 : ℂ) ∈ interior (coreClosure 79) := by
  let ds : List {d : ℤ // |d| ≤ (79 : ℤ)} := [⟨18,by norm_num⟩, ⟨-72,by norm_num⟩, ⟨-74,by norm_num⟩, ⟨-79,by norm_num⟩, ⟨-79,by norm_num⟩, ⟨47,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 18494347/1944000) (by norm_num) 79 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B08. -/
theorem b08_mem_interior : (1049/100 : ℂ) ∈ interior (coreClosure 98) := by
  let ds : List {d : ℤ // |d| ≤ (98 : ℤ)} := [⟨20,by norm_num⟩, ⟨-90,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 1049/100) (by norm_num) 98 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B09. -/
theorem b09_mem_interior : (13143/1250 : ℂ) ∈ interior (coreClosure 99) := by
  let ds : List {d : ℤ // |d| ≤ (99 : ℤ)} := [⟨20,by norm_num⟩, ⟨-90,by norm_num⟩, ⟨-92,by norm_num⟩, ⟨-99,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 13143/1250) (by norm_num) 99 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B10. -/
theorem b10_mem_interior : (40517/3520 : ℂ) ∈ interior (coreClosure 119) := by
  let ds : List {d : ℤ // |d| ≤ (119 : ℤ)} := [⟨22,by norm_num⟩, ⟨-110,by norm_num⟩, ⟨-113,by norm_num⟩, ⟨-111,by norm_num⟩, ⟨-119,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 40517/3520) (by norm_num) 119 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B11. -/
theorem b11_mem_interior : (6916781/552960 : ℂ) ∈ interior (coreClosure 142) := by
  let ds : List {d : ℤ // |d| ≤ (142 : ℤ)} := [⟨24,by norm_num⟩, ⟨-132,by norm_num⟩, ⟨-135,by norm_num⟩, ⟨-142,by norm_num⟩, ⟨-92,by norm_num⟩, ⟨131,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 6916781/552960) (by norm_num) 142 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B12. -/
theorem b12_mem_interior : (237440133/17576000 : ℂ) ∈ interior (coreClosure 167) := by
  let ds : List {d : ℤ // |d| ≤ (167 : ℤ)} := [⟨26,by norm_num⟩, ⟨-156,by norm_num⟩, ⟨-159,by norm_num⟩, ⟨-167,by norm_num⟩, ⟨-151,by norm_num⟩, ⟨167,by norm_num⟩, ⟨147,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 237440133/17576000) (by norm_num) 167 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B13. -/
theorem b13_mem_interior : (2547793/175616 : ℂ) ∈ interior (coreClosure 194) := by
  let ds : List {d : ℤ // |d| ≤ (194 : ℤ)} := [⟨28,by norm_num⟩, ⟨-182,by norm_num⟩, ⟨-186,by norm_num⟩, ⟨-180,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 2547793/175616) (by norm_num) 194 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B14. -/
theorem b14_mem_interior : (16746689/1080000 : ℂ) ∈ interior (coreClosure 223) := by
  let ds : List {d : ℤ // |d| ≤ (223 : ℤ)} := [⟨30,by norm_num⟩, ⟨-210,by norm_num⟩, ⟨-214,by norm_num⟩, ⟨-223,by norm_num⟩, ⟨-71,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 16746689/1080000) (by norm_num) 223 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B15. -/
theorem b15_mem_interior : (540893589/32768000 : ℂ) ∈ interior (coreClosure 254) := by
  let ds : List {d : ℤ // |d| ≤ (254 : ℤ)} := [⟨32,by norm_num⟩, ⟨-240,by norm_num⟩, ⟨-244,by norm_num⟩, ⟨-254,by norm_num⟩, ⟨-147,by norm_num⟩, ⟨246,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 540893589/32768000) (by norm_num) 254 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B16. -/
theorem b16_mem_interior : (137620477/7860800 : ℂ) ∈ interior (coreClosure 287) := by
  let ds : List {d : ℤ // |d| ≤ (287 : ℤ)} := [⟨34,by norm_num⟩, ⟨-272,by norm_num⟩, ⟨-276,by norm_num⟩, ⟨-287,by norm_num⟩, ⟨-239,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 137620477/7860800) (by norm_num) 287 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B17. -/
theorem b17_mem_interior : (863490317/46656000 : ℂ) ∈ interior (coreClosure 322) := by
  let ds : List {d : ℤ // |d| ≤ (322 : ℤ)} := [⟨36,by norm_num⟩, ⟨-306,by norm_num⟩, ⟨-310,by norm_num⟩, ⟨-322,by norm_num⟩, ⟨-322,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 863490317/46656000) (by norm_num) 322 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B18. -/
theorem b18_mem_interior : (1070288937/54872000 : ℂ) ∈ interior (coreClosure 359) := by
  let ds : List {d : ℤ // |d| ≤ (359 : ℤ)} := [⟨38,by norm_num⟩, ⟨-342,by norm_num⟩, ⟨-347,by norm_num⟩, ⟨-359,by norm_num⟩, ⟨-101,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 1070288937/54872000) (by norm_num) 359 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B19. -/
theorem b19_mem_interior : (262471129/12800000 : ℂ) ∈ interior (coreClosure 398) := by
  let ds : List {d : ℤ // |d| ≤ (398 : ℤ)} := [⟨40,by norm_num⟩, ⟨-380,by norm_num⟩, ⟨-385,by norm_num⟩, ⟨-398,by norm_num⟩, ⟨-214,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 262471129/12800000) (by norm_num) 398 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

/-- The exact bounded word realizes the actual interior witness for B20. -/
theorem b20_mem_interior : (1593324361/74088000 : ℂ) ∈ interior (coreClosure 439) := by
  let ds : List {d : ℤ // |d| ≤ (439 : ℤ)} := [⟨42,by norm_num⟩, ⟨-420,by norm_num⟩, ⟨-425,by norm_num⟩, ⟨-439,by norm_num⟩, ⟨-348,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 1593324361/74088000) (by norm_num) 439 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

end ArithmeticTopology.BoundedSeparatorWitnesses
