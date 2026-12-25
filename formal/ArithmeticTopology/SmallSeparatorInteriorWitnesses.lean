import ArithmeticTopology.ParameterPersistence

noncomputable section
namespace ArithmeticTopology.SmallSeparatorInteriorWitnesses

theorem s14_mem_interior : (407/100:ℂ)∈interior (coreClosure 13) := by
  let ds : List {d:ℤ // |d|≤(13:ℤ)} := [⟨7,by norm_num⟩, ⟨-8,by norm_num⟩, ⟨-13,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 407/100) (by norm_num) 13 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

theorem s15_mem_interior : (221/50:ℂ)∈interior (coreClosure 14) := by
  let ds : List {d:ℤ // |d|≤(14:ℤ)} := [⟨8,by norm_num⟩, ⟨-13,by norm_num⟩, ⟨-9,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 221/50) (by norm_num) 14 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

theorem s16_mem_interior : (112/25:ℂ)∈interior (coreClosure 15) := by
  let ds : List {d:ℤ // |d|≤(15:ℤ)} := [⟨8,by norm_num⟩, ⟨-12,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 112/25) (by norm_num) 15 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

theorem s17_mem_interior : (45327/10000:ℂ)∈interior (coreClosure 16) := by
  let ds : List {d:ℤ // |d|≤(16:ℤ)} := [⟨8,by norm_num⟩, ⟨-12,by norm_num⟩, ⟨-13,by norm_num⟩, ⟨-13,by norm_num⟩, ⟨-16,by norm_num⟩]
  have he := ParameterPersistence.real_jet_trace_entry_interior_core
    (x := 45327/10000) (by norm_num) 16 (by norm_num) (by norm_num) ds
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.tau,abs_div])
    (by norm_num [ds,InvariantOrbits.run,InvariantOrbits.realStep,StripInvariance.sigma,abs_div])
  norm_num at he ⊢
  exact he

end ArithmeticTopology.SmallSeparatorInteriorWitnesses
