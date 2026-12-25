import ArithmeticTopology.HeightTwoBufferedRegionChecker

noncomputable section
namespace ArithmeticTopology.HeightTwoBufferedStripChecker
open HeightTwoStripChecker HeightTwoRegionChecker HeightTwoDiamond CentralWords

/-- A checked interval chain supplies an actual admissible return word. -/
theorem chainCheck_buffered {lo hi : ℚ} {eps : ℝ} (l r : ℚ) (prev : Line) (ps : List (Piece lo hi))
    (hc : chainCheck l r prev ps=true)
    (hregions : ∀p∈ps, ∀{t u v:ℝ}, (lo:ℝ)≤t → t≤(hi:ℝ) → Satisfies p.region.cuts u v →
      |(coord (run t⁻¹ (state u v) p.region.word)).1|+|(coord (run t⁻¹ (state u v) p.region.word)).2|≤1-eps) {t u v : ℝ}
    (ht0 : (lo:ℝ)≤t) (ht1 : t≤(hi:ℝ)) (hl : (l:ℝ)≤u) (hr : u≤(r:ℝ))
    (hv0 : prev.eval u≤v) (hv1 : v≤roofLine.eval u)
    (hguard : prev.eval u<v ∨ ps≠[]) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧
      |(coord (run t⁻¹ (state u v) ds)).1|+|(coord (run t⁻¹ (state u v) ds)).2|≤1-eps := by
  induction ps generalizing prev with
  | nil =>
    have hh := lineCheck_sound l r roofLine prev hc hl hr
    have hstrict : prev.eval u<v := hguard.resolve_right (by simp)
    linarith
  | cons p ps ih =>
    simp only [chainCheck,Bool.and_eq_true] at hc
    by_cases hv : v≤p.upper.eval u
    · have hvp := (lineCheck_sound l r p.lower prev hc.1.2 hl hr).trans hv0
      have hp := pieceCheck_sound l r p hc.1.1 hl hr hvp hv
      obtain ⟨hd,hn,hL,_⟩ := HeightTwoRegionChecker.regionCheck_sound lo hi p.region.word p.region.cuts p.region.checked ht0 ht1 hp
      exact ⟨p.region.word,hd,hn,hL,hregions p (by simp) ht0 ht1 hp⟩
    · exact ih p.upper hc.2 (fun p hp => hregions p (by simp [hp])) (le_of_lt (lt_of_not_ge hv)) (Or.inl (lt_of_not_ge hv))

/-- The complete closed half-diamond is covered by a checked rational
partition, with an actual word at every real point. -/
theorem stripsCheck_buffered {lo hi : ℚ} {eps : ℝ} (start : ℚ) (ss : List (Strip lo hi))
    (hc : stripsCheck start ss=true) (hne : ss≠[])
    (hregions : ∀s∈ss,∀p∈s.pieces, ∀{t u v:ℝ}, (lo:ℝ)≤t → t≤(hi:ℝ) → Satisfies p.region.cuts u v →
      |(coord (run t⁻¹ (state u v) p.region.word)).1|+|(coord (run t⁻¹ (state u v) p.region.word)).2|≤1-eps) {t u v : ℝ}
    (ht0 : (lo:ℝ)≤t) (ht1 : t≤(hi:ℝ)) (hu0 : (start:ℝ)≤u) (hu1 : u≤1)
    (hv0 : u-1≤v) (hv1 : v≤1-u) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧
      |(coord (run t⁻¹ (state u v) ds)).1|+|(coord (run t⁻¹ (state u v) ds)).2|≤1-eps := by
  induction ss generalizing start with
  | nil => exact False.elim (hne rfl)
  | cons s ss ih =>
    simp only [stripsCheck,Bool.and_eq_true] at hc
    obtain ⟨hs0,hs1⟩ := of_decide_eq_true hc.1.1.1
    have hpieces : s.pieces≠[] := List.length_pos_iff.mp (of_decide_eq_true hc.1.1.2)
    by_cases hu : u≤(s.right:ℝ)
    · apply chainCheck_buffered s.left s.right floorLine s.pieces hc.1.2 (hregions s (by simp)) ht0 ht1
        (by simpa only [hs0] using hu0) hu
      · simpa [floorLine,Line.eval] using hv0
      · simpa [roofLine,Line.eval,sub_eq_add_neg,add_comm] using hv1
      · exact Or.inr hpieces
    · have hss : ss≠[] := by
        intro he
        subst ss
        have hh : s.right=1 := of_decide_eq_true hc.2
        have hr : (s.right:ℝ)=1 := by exact_mod_cast hh
        linarith
      exact ih s.right hc.2 hss (fun s hs => hregions s (by simp [hs])) (le_of_lt (lt_of_not_ge hu))

end ArithmeticTopology.HeightTwoBufferedStripChecker
#print axioms ArithmeticTopology.HeightTwoBufferedStripChecker.chainCheck_buffered
#print axioms ArithmeticTopology.HeightTwoBufferedStripChecker.stripsCheck_buffered
