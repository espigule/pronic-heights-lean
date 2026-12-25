import ArithmeticTopology.HeightTwoBufferedStripChecker

noncomputable section
namespace ArithmeticTopology.HeightTwoBufferedReflection
open HeightTwoDiamond CentralWords

def gauge (s : ℝ×ℝ) : ℝ := |(coord s).1|+|(coord s).2|

theorem gauge_neg (s : ℝ×ℝ) : gauge (-s)=gauge s := by
  dsimp [gauge,coord]
  simp only [mul_neg,neg_div,←neg_add,abs_neg]

theorem return_of_half {x eps : ℝ}
    (hhalf : ∀u v:ℝ, 0≤u → u≤1 → u-1≤v → v≤1-u →
      ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧
        gauge (run x (state u v) ds)≤1-eps) :
    ∀s:ℝ×ℝ, diamond s → ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      0<ds.length ∧ ds.length≤10 ∧ gauge (run x s ds)≤1-eps := by
  have hpos (s:ℝ×ℝ) (hs:diamond s) (hu:0≤(coord s).1) :
      ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧ gauge (run x s ds)≤1-eps := by
    have hu1 : (coord s).1≤1 := by
      have hh := abs_nonneg (coord s).2
      dsimp [diamond] at hs
      rw [abs_of_nonneg hu] at hs
      linarith
    have hv : |(coord s).2|≤1-(coord s).1 := by
      dsimp [diamond] at hs
      rw [abs_of_nonneg hu] at hs
      linarith
    obtain ⟨ds,hd,hn,hl,hr⟩ := hhalf (coord s).1 (coord s).2 hu hu1
      (by have := (abs_le.mp hv).1; linarith) (abs_le.mp hv).2
    exact ⟨ds,hd,hn,hl,by simpa only [state_coord] using hr⟩
  intro s hs
  by_cases hu : 0≤(coord s).1
  · exact hpos s hs hu
  · have hn : 0≤(coord (-s)).1 := by
      dsimp [coord] at hu ⊢
      linarith
    obtain ⟨ds,hd,hl,hu,hr⟩ := hpos (-s) ((diamond_neg s).mpr hs) hn
    refine ⟨ds.map Neg.neg,?_,by simpa,by simpa,?_⟩
    · intro d hm
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      simpa only [abs_neg] using hd e he
    · have hrun := run_neg x (-s) ds
      simp only [neg_neg] at hrun
      rw [hrun,gauge_neg]
      exact hr

end ArithmeticTopology.HeightTwoBufferedReflection
#print axioms ArithmeticTopology.HeightTwoBufferedReflection.gauge_neg
#print axioms ArithmeticTopology.HeightTwoBufferedReflection.return_of_half
