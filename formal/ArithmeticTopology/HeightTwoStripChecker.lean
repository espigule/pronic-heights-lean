import ArithmeticTopology.HeightTwoRegionChecker

/-! Exact rational strip-chain coverage, with individually checked actual words. -/
namespace ArithmeticTopology.HeightTwoStripChecker
open HeightTwoRegionChecker HeightTwoDiamond CentralWords

structure CertifiedRegion (lo hi : ℚ) where
  word : List ℤ
  cuts : List Cut
  checked : regionCheck lo hi word cuts=true

structure Line where
  m : ℚ
  b : ℚ
  deriving DecidableEq

def Line.evalQ (f : Line) (u : ℚ) : ℚ := f.m*u+f.b

def lineCheck (l r : ℚ) (f g : Line) : Bool :=
  decide (f.evalQ l≤g.evalQ l ∧ f.evalQ r≤g.evalQ r)

def cutLine (c : Cut) (f : Line) : Line := ⟨c.a+c.b*f.m,c.b*f.b⟩

structure Piece (lo hi : ℚ) where
  region : CertifiedRegion lo hi
  lower : Line
  upper : Line

def pieceCheck {lo hi : ℚ} (l r : ℚ) (p : Piece lo hi) : Bool :=
  p.region.cuts.all (fun c=>lineCheck l r (cutLine c p.lower) ⟨0,c.c⟩ &&
    lineCheck l r (cutLine c p.upper) ⟨0,c.c⟩)

def floorLine : Line := ⟨1,-1⟩
def roofLine : Line := ⟨-1,1⟩

def chainCheck {lo hi : ℚ} (l r : ℚ) (prev : Line) : List (Piece lo hi) → Bool
  | [] => lineCheck l r roofLine prev
  | p::ps => pieceCheck l r p && lineCheck l r p.lower prev && chainCheck l r p.upper ps

structure Strip (lo hi : ℚ) where
  left : ℚ
  right : ℚ
  pieces : List (Piece lo hi)

def stripsCheck {lo hi : ℚ} (start : ℚ) : List (Strip lo hi) → Bool
  | [] => decide (start=1)
  | s::ss => decide (s.left=start ∧ s.left≤s.right) &&
      decide (0<s.pieces.length) && chainCheck s.left s.right floorLine s.pieces && stripsCheck s.right ss

noncomputable section

def Line.eval (f : Line) (u : ℝ) : ℝ := (f.m:ℝ)*u+f.b

private theorem affine_le {a b c d l r u : ℝ} (hl : l≤u) (hr : u≤r)
    (h0 : a*l+b≤c*l+d) (h1 : a*r+b≤c*r+d) : a*u+b≤c*u+d := by
  by_cases h : a≤c
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  · have h' : c≤a := le_of_lt (lt_of_not_ge h)
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h')]

/-- Rational endpoint checks prove the full affine inequality. -/
theorem lineCheck_sound (l r : ℚ) (f g : Line) (hc : lineCheck l r f g=true)
    {u : ℝ} (hl : (l:ℝ)≤u) (hr : u≤(r:ℝ)) : f.eval u≤g.eval u := by
  obtain ⟨h0,h1⟩ := of_decide_eq_true hc
  have h0' : (f.m:ℝ)*(l:ℝ)+f.b≤(g.m:ℝ)*(l:ℝ)+g.b := by exact_mod_cast h0
  have h1' : (f.m:ℝ)*(r:ℝ)+f.b≤(g.m:ℝ)*(r:ℝ)+g.b := by exact_mod_cast h1
  exact affine_le hl hr h0' h1'

/-- Every point of a checked closed trapezoid satisfies all four actual
word constraints, including its edges and degenerate vertical sections. -/
theorem pieceCheck_sound {lo hi : ℚ} (l r : ℚ) (p : Piece lo hi)
    (hc : pieceCheck l r p=true) {u v : ℝ} (hl : (l:ℝ)≤u) (hr : u≤(r:ℝ))
    (hv0 : p.lower.eval u≤v) (hv1 : v≤p.upper.eval u) : Satisfies p.region.cuts u v := by
  intro c hm
  have hh := List.all_eq_true.mp hc c hm
  simp only [Bool.and_eq_true] at hh
  have h0 := lineCheck_sound l r (cutLine c p.lower) ⟨0,c.c⟩ hh.1 hl hr
  have h1 := lineCheck_sound l r (cutLine c p.upper) ⟨0,c.c⟩ hh.2 hl hr
  have he0 : (cutLine c p.lower).eval u=(c.a:ℝ)*u+c.b*p.lower.eval u := by
    dsimp [cutLine,Line.eval]; push_cast; ring
  have he1 : (cutLine c p.upper).eval u=(c.a:ℝ)*u+c.b*p.upper.eval u := by
    dsimp [cutLine,Line.eval]; push_cast; ring
  rw [he0] at h0
  rw [he1] at h1
  simp only [Line.eval,Rat.cast_zero,zero_mul,zero_add] at h0 h1
  by_cases hb : 0≤(c.b:ℝ)
  · have hh := mul_le_mul_of_nonneg_left hv1 hb
    dsimp [Line.eval] at hh
    linarith only [h1, hh]
  · have hh := mul_le_mul_of_nonpos_left hv0 (le_of_lt (lt_of_not_ge hb))
    dsimp [Line.eval] at hh
    linarith only [h0, hh]

/-- A checked interval chain supplies an actual admissible return word. -/
theorem chainCheck_sound {lo hi : ℚ} (l r : ℚ) (prev : Line) (ps : List (Piece lo hi))
    (hc : chainCheck l r prev ps=true) {t u v : ℝ}
    (ht0 : (lo:ℝ)≤t) (ht1 : t≤(hi:ℝ)) (hl : (l:ℝ)≤u) (hr : u≤(r:ℝ))
    (hv0 : prev.eval u≤v) (hv1 : v≤roofLine.eval u)
    (hguard : prev.eval u<v ∨ ps≠[]) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧
      diamond (run t⁻¹ (state u v) ds) := by
  induction ps generalizing prev with
  | nil =>
    have hh := lineCheck_sound l r roofLine prev hc hl hr
    have hstrict : prev.eval u<v := hguard.resolve_right (by simp)
    linarith
  | cons p ps ih =>
    simp only [chainCheck,Bool.and_eq_true] at hc
    by_cases hv : v≤p.upper.eval u
    · have hvp := (lineCheck_sound l r p.lower prev hc.1.2 hl hr).trans hv0
      exact ⟨p.region.word,regionCheck_sound lo hi p.region.word p.region.cuts p.region.checked ht0 ht1
        (pieceCheck_sound l r p hc.1.1 hl hr hvp hv)⟩
    · exact ih p.upper hc.2 (le_of_lt (lt_of_not_ge hv)) (Or.inl (lt_of_not_ge hv))

/-- The complete closed half-diamond is covered by a checked rational
partition, with an actual word at every real point. -/
theorem stripsCheck_sound {lo hi : ℚ} (start : ℚ) (ss : List (Strip lo hi))
    (hc : stripsCheck start ss=true) (hne : ss≠[]) {t u v : ℝ}
    (ht0 : (lo:ℝ)≤t) (ht1 : t≤(hi:ℝ)) (hu0 : (start:ℝ)≤u) (hu1 : u≤1)
    (hv0 : u-1≤v) (hv1 : v≤1-u) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧
      diamond (run t⁻¹ (state u v) ds) := by
  induction ss generalizing start with
  | nil => exact False.elim (hne rfl)
  | cons s ss ih =>
    simp only [stripsCheck,Bool.and_eq_true] at hc
    obtain ⟨hs0,hs1⟩ := of_decide_eq_true hc.1.1.1
    have hpieces : s.pieces≠[] := List.length_pos_iff.mp (of_decide_eq_true hc.1.1.2)
    by_cases hu : u≤(s.right:ℝ)
    · apply chainCheck_sound s.left s.right floorLine s.pieces hc.1.2 ht0 ht1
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
      exact ih s.right hc.2 hss (le_of_lt (lt_of_not_ge hu))

end
end ArithmeticTopology.HeightTwoStripChecker
#print axioms ArithmeticTopology.HeightTwoStripChecker.lineCheck_sound
#print axioms ArithmeticTopology.HeightTwoStripChecker.pieceCheck_sound
#print axioms ArithmeticTopology.HeightTwoStripChecker.chainCheck_sound
#print axioms ArithmeticTopology.HeightTwoStripChecker.stripsCheck_sound
