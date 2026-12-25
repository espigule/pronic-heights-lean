import ArithmeticTopology.HeightTwoDiamondTopology

noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoEndpointGap
open CentralWords HeightTwoDiamondTransfer HeightTwoDiamondTopology

theorem continuous_state_run (r : ℝ) (ds : List ℤ) : Continuous (fun s:ℝ×ℝ=>run r s ds) := by
  induction ds with
  | nil => exact continuous_id
  | cons d ds ih =>
    change Continuous (fun s:ℝ×ℝ=>run r (step r s d) ds)
    exact ih.comp (by unfold step; fun_prop)

/-- Strict returns give a uniform endpoint separation from the diamond,
once all finite strict entries at that endpoint have been excluded. -/
theorem gap_of_no_strict_entry {r : ℝ}
    (hreturn : ∀s:ℝ×ℝ, HeightTwoDiamond.diamond s→
      ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ diamondSize (run r s ds)<1)
    (hno : ∀ds:List ℤ, HeightTwoDiamond.Admissible ds→¬diamondSize (run r (1,1) ds)<1) :
    ∃eps:ℝ, 0<eps ∧ ∀ds:List ℤ, HeightTwoDiamond.Admissible ds→
      1+eps≤diamondSize (run r (1,1) ds) := by
  let W : Set (ℝ×ℝ) := ⋃ds:{ds:List ℤ // HeightTwoDiamond.Admissible ds},
    {s:ℝ×ℝ | diamondSize (run r s ds.val)<1}
  have hW : IsOpen W := by
    apply isOpen_iUnion
    intro ds
    exact isOpen_lt (continuous_size.comp (continuous_state_run r ds.val)) continuous_const
  have hcover : {s:ℝ×ℝ | HeightTwoDiamond.diamond s}⊆W := by
    intro s hs
    obtain ⟨ds,ha,he⟩ := hreturn s hs
    exact mem_iUnion.mpr ⟨⟨ds,ha⟩,he⟩
  obtain ⟨eps,heps,hbuffer⟩ := open_diamond_buffer hW hcover
  refine ⟨eps,heps,?_⟩
  intro ds ha
  by_contra hn
  have hw := hbuffer (run r (1,1) ds) (le_of_lt (lt_of_not_ge hn))
  obtain ⟨tail,ht⟩ := mem_iUnion.mp hw
  have hadm : HeightTwoDiamond.Admissible (ds++tail.val) := by
    intro d hd
    rcases List.mem_append.mp hd with hl|hr
    · exact ha d hl
    · exact tail.property d hr
  apply hno (ds++tail.val) hadm
  simpa only [run_append] using ht

end ArithmeticTopology.HeightTwoEndpointGap
#print axioms ArithmeticTopology.HeightTwoEndpointGap.continuous_state_run
#print axioms ArithmeticTopology.HeightTwoEndpointGap.gap_of_no_strict_entry
