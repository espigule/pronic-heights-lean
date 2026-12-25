import ArithmeticTopology.ParameterConnectedness

/-! Connectedness of the full actual polynomial root closure away from zero. -/
noncomputable section
open Set
namespace ArithmeticTopology.WholeRootConnectedness
open ParameterDisk ParameterConnectedness AntennaRetraction

theorem nonzero_decomposition (h : ℕ) :
    rootClosure (h:ℤ) \ {0} = diskRoots h ∪ closedExteriorRoots (h:ℤ) := by
  ext z
  constructor
  · rintro ⟨hz,hz0⟩
    have hn : z≠0 := by simpa only [mem_singleton_iff] using hz0
    by_cases hb : ‖z‖≤1
    · exact Or.inl ⟨hz,by simpa only [Int.cast_natCast] using
        RealSlice.rootClosure_norm_lower (by positivity : (0:ℤ)≤h) hz hn,hb⟩
    · exact Or.inr ⟨hz,(lt_of_not_ge hb).le⟩
  · rintro (hz | hz)
    · exact ⟨hz.1,by simpa only [mem_singleton_iff] using diskRoots_nonzero hz⟩
    · refine ⟨hz.1,?_⟩
      have hn : z≠0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz.2)
      simpa only [mem_singleton_iff] using hn

theorem nonzero_rootClosure_connected {h : ℕ} (hh : 1≤h) :
    IsConnected (rootClosure (h:ℤ) \ {0}) := by
  rw [nonzero_decomposition]
  have hu : (1:ℂ)∈diskRoots h := unit_circle_subset_diskRoots hh (by simp)
  exact (diskRoots_connected hh).union ⟨1,hu,hu.1,by simp⟩
    (closedExteriorRoots_connected hh)

theorem nonzero_rootClosure_isCompact (h : ℕ) :
    IsCompact (rootClosure (h:ℤ) \ {0}) := by
  rw [nonzero_decomposition,← inverse_diskRoots]
  exact (diskRoots_isCompact h).union
    ((diskRoots_isCompact h).image_of_continuousOn
      (continuousOn_inv₀.mono (fun _ hz => diskRoots_nonzero hz)))

end ArithmeticTopology.WholeRootConnectedness
#print axioms ArithmeticTopology.WholeRootConnectedness.nonzero_decomposition
#print axioms ArithmeticTopology.WholeRootConnectedness.nonzero_rootClosure_connected
#print axioms ArithmeticTopology.WholeRootConnectedness.nonzero_rootClosure_isCompact
