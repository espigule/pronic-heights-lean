import ArithmeticTopology.PronicCentralWords

noncomputable section
namespace ArithmeticTopology.PronicReturnCoefficients
open PronicCentralWords
set_option maxHeartbeats 1000000

theorem rational_bounds {a r : ℝ} (ha : 7≤a) (hrlo : a-1/2≤r) :
    0≤(a*(a+1)-1/4)/(a*r) ∧ (a*(a+1)-1/4)/(a*r)≤16/13 ∧
    0≤1/a+1/r ∧ 1/a+1/r≤27/91 ∧
    0≤1/(a*r) ∧ 1/(a*r)≤2/91 ∧
    0≤(r+1)/r ∧ (r+1)/r≤15/13 ∧ 1/r≤2/13 := by
  have ha0 : 0<a := by linarith
  have hr : 13/2≤r := by linarith
  have hr0 : 0<r := by linarith
  have har : 91/2≤a*r := by
    nlinarith [mul_nonneg (show 0≤a-7 by linarith) (show 0≤r-13/2 by linarith)]
  have hi : 1/a≤1/7 := (div_le_div_iff₀ ha0 (by norm_num)).mpr (by linarith)
  have hj : 1/r≤2/13 := (div_le_div_iff₀ hr0 (by norm_num)).mpr (by linarith)
  refine ⟨?_,?_,by positivity,by linarith,by positivity,?_,by positivity,?_,hj⟩
  · apply div_nonneg _ (by positivity)
    nlinarith only [ha]
  · apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [mul_nonneg ha0.le (show 0≤r-(a-1/2) by linarith),
      mul_nonneg ha0.le (show 0≤a-7 by linarith)]
  · exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  · exact (div_le_div_iff₀ hr0 (by norm_num)).mpr (by linarith)

theorem g_bounds {x : ℝ} (hx : 15/2≤x) {ell : ℕ} (hell : ell=0 ∨ ell=1) :
    0≤g x ell ∧ g x ell≤34/195 := by
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hg : (x+1)/((x-1)*x)≤34/195 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith [sq_nonneg (x-15/2)]
  constructor
  · dsimp [g]; positivity
  · rcases hell with rfl | rfl
    · simpa [g] using hg
    · have hid : g x 1=((x+1)/((x-1)*x))/x := by dsimp [g]; rw [div_div]; congr 1; ring
      rw [hid]
      have hpos : 0≤(x+1)/((x-1)*x) := by positivity
      exact (div_le_self hpos (by linarith : 1≤x)).trans hg

theorem kappa_difference {q x : ℝ} (hq : 8≤q) (hx : q-1/2≤x) (hxq : x≤q)
    {ell : ℕ} (hell : ell=0 ∨ ell=1) :
    0≤x*g x ell-q*g q ell ∧ x*g x ell-q*g q ell≤2*(q-x)/((q-1)*(x-1)) := by
  have hx0 : 0<x := by linarith
  have hq0 : 0<q := by linarith
  have hx1 : 0<x-1 := by linarith
  have hq1 : 0<q-1 := by linarith
  have hd : 0≤q-x := by linarith
  rcases hell with rfl | rfl
  · have hid : x*g x 0-q*g q 0=2*(q-x)/((q-1)*(x-1)) := by
      dsimp [g]
      field_simp
      ring
    rw [hid]
    exact ⟨by positivity,le_rfl⟩
  · have hid : x*g x 1-q*g q 1=(q-x)*(q*x+q+x-1)/((q-1)*(x-1)*q*x) := by
      dsimp [g]
      field_simp
      ring
    rw [hid]
    constructor
    · apply div_nonneg (mul_nonneg hd _) (by positivity)
      nlinarith [mul_pos hx0 hq0]
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh : 0≤(q-x)*((q-1)*(x-1))*((q-1)*(x-1)) := by positivity
      nlinarith only [hh]

theorem L_bounds {x m : ℝ} (hx : 15/2≤x) (hm : 4≤m)
    {ell : ℕ} (hell : ell=0 ∨ ell=1) :
    -m≤(ell:ℝ)+1-m+x/(x-1)-x/(x+1) ∧
    (ell:ℝ)+1-m+x/(x-1)-x/(x+1)≤0 := by
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hp : 0<x+1 := by linarith
  have hu : x/(x-1)≤15/13 := (div_le_div_iff₀ hr (by norm_num)).mpr (by linarith)
  have hu0 : 1≤x/(x-1) := (le_div_iff₀ hr).mpr (by linarith)
  have hv : x/(x+1)≤1 := (div_le_one hp).mpr (by linarith)
  have hv0 : 0≤x/(x+1) := by positivity
  rcases hell with rfl | rfl <;> norm_num only [Nat.cast_zero,Nat.cast_one] <;>
    constructor <;> linarith

end ArithmeticTopology.PronicReturnCoefficients
#print axioms ArithmeticTopology.PronicReturnCoefficients.rational_bounds
#print axioms ArithmeticTopology.PronicReturnCoefficients.g_bounds
#print axioms ArithmeticTopology.PronicReturnCoefficients.kappa_difference
#print axioms ArithmeticTopology.PronicReturnCoefficients.L_bounds
