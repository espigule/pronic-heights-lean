import ArithmeticTopology.CentralWords
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Archimedean

/-! Integer forcing excludes bounded marked jets beyond a pronic endpoint. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithmeticTopology.PronicOrbitExclusion

private theorem first_digit {q d : ℤ} {x : ℝ} (hq : 2 ≤ q) (hx : (q:ℝ)<x)
    (hzero : (x-1)^2 ≤ (q:ℝ)*(q-1))
    (hp : -(q:ℝ)*(q-1) ≤ (x-1)*(x-d))
    (hv : (x-1)^2*(2*x-d) ≤ (q:ℝ)*(q-1)) : d=2*q-1 := by
  have hqR : (2:ℝ)≤q := by exact_mod_cast hq
  have hr : 0<x-1 := by linarith
  have hr2 : 0<(x-1)^2 := sq_pos_of_pos hr
  have hxu : x<(q:ℝ)+1 := by
    by_contra hh
    have hs : 0≤(x-1-(q:ℝ))*(x-1+(q:ℝ)) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have htw : (q:ℝ)*(q-1)<2*(x-1)^2 := by
    have hs : 0<((x-1)-(q-1))*((x-1)+(q-1)) := mul_pos (by linarith) (by linarith)
    have hpq : 0≤((q:ℝ)-1)*((q:ℝ)-2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hvlt : 2*x-(d:ℝ)<2 := by
    by_contra hh
    have he := mul_nonneg hr2.le (show 0≤2*x-(d:ℝ)-2 by linarith)
    nlinarith
  have hlo : 2*q-1≤d := by
    by_contra hh
    have hd : d≤2*q-2 := by omega
    have hdR : (d:ℝ)≤2*(q:ℝ)-2 := by exact_mod_cast hd
    linarith
  have hprod : 0<(x-(q:ℝ))*((q:ℝ)+1-x) := mul_pos (by linarith) (by linarith)
  have hup : d<2*q := by
    by_contra hh
    have hd : 2*q≤d := by omega
    have hdR : 2*(q:ℝ)≤d := by exact_mod_cast hd
    have hs := mul_nonneg hr.le (sub_nonneg.mpr hdR)
    nlinarith
  omega

/-- An actual integer-digit marked orbit with the sharp geometric tail bounds
cannot exist to the right of the pronic endpoint. -/
theorem no_bounded_orbit {q : ℤ} {x : ℝ} (hq : 2≤q) (hx : (q:ℝ)<x)
    (s : ℕ→ℝ×ℝ) (d : ℕ→ℤ) (hs : s 0=(1,1))
    (hb : ∀ n, |(s n).1|≤((q:ℝ)*(q-1))/(x-1) ∧
      |(s n).2|≤((q:ℝ)*(q-1))/(x-1)^2)
    (ht : ∀ n, s (n+1)=CentralWords.step x (s n) (d n)) : False := by
  have hqR : (2:ℝ)≤q := by exact_mod_cast hq
  have hx2 : 2<x := by linarith
  have hx0 : 0<x := by linarith
  have hqm : 0<(q:ℝ)-1 := by linarith
  have hr : 0<x-1 := by linarith
  have hr2 : 0<(x-1)^2 := sq_pos_of_pos hr
  have hscaled n : -(q:ℝ)*(q-1)≤(x-1)*(s n).1 ∧
      (x-1)^2*(s n).2≤(q:ℝ)*(q-1) := by
    have hp : (-(q:ℝ)*(q-1))/(x-1)≤(s n).1 := by
      simpa only [neg_mul,neg_div] using (abs_le.mp (hb n).1).1
    have hv := (abs_le.mp (hb n).2).2
    constructor
    · simpa only [mul_comm] using (div_le_iff₀ hr).mp hp
    · simpa only [mul_comm] using (le_div_iff₀ hr2).mp hv
  have hz : (x-1)^2≤(q:ℝ)*(q-1) := by simpa [hs] using (hscaled 0).2
  have hstep0 : s 1=(x-d 0,2*x-d 0) := by
    simpa [hs,CentralWords.step,two_mul] using ht 0
  have hd0 : d 0=2*q-1 := first_digit hq hx hz
    (by simpa [hstep0] using (hscaled 1).1)
    (by simpa [hstep0] using (hscaled 1).2)
  let U : ℕ→ℝ := fun n => (x-1)*(s (n+1)).1+((q:ℝ)-1)^2
  let W : ℕ→ℝ := fun n => (x-1)^2*(s (n+1)).2-((q:ℝ)-1)^2
  have hUb n : -((q:ℝ)-1)≤U n := by
    have hh := (hscaled (n+1)).1
    dsimp [U]
    nlinarith only [hh]
  have hWb n : W n≤(q:ℝ)-1 := by
    have hh := (hscaled (n+1)).2
    dsimp [W]
    nlinarith only [hh]
  have hU0 : U 0=(x-(q:ℝ))^2 := by
    dsimp [U]
    rw [hstep0,hd0]
    push_cast
    ring
  have hW0 : W 0=(x-(q:ℝ))*(2*(x-1)^2+x+(q:ℝ)-2) := by
    dsimp [W]
    rw [hstep0,hd0]
    push_cast
    ring
  have hrec n :
      U (n+1)=x*U n-(x-1)*((d (n+1):ℝ)+((q:ℝ)-1)^2) ∧
      W (n+1)=x*W n+x*(x-1)*U n-(x-1)^2*((d (n+1):ℝ)+((q:ℝ)-1)^2) := by
    dsimp [U,W]
    rw [ht (n+1)]
    dsimp [CentralWords.step]
    constructor <;> ring
  have hdelta : 0<x-(q:ℝ) := sub_pos.mpr hx
  have hinit : 0≤U 0 ∧ x*((q:ℝ)-1)*U 0<(x-(q:ℝ))*W 0 := by
    rw [hU0,hW0]
    constructor
    · positivity
    · have h2 : 0<2*x-(q:ℝ) := by linarith
      have hp : 0<(x-(q:ℝ))^2*(x-1)*(2*x-(q:ℝ)) := by positivity
      nlinarith only [hp]
  have hforce n (hu : 0≤U n) (hc : x*((q:ℝ)-1)*U n<(x-(q:ℝ))*W n) :
      d (n+1) = -((q-1)^2) := by
    have hw : 0<W n := by
      have hp : 0≤x*((q:ℝ)-1)*U n := by positivity
      exact pos_of_mul_pos_right (lt_of_le_of_lt hp hc) hdelta.le
    have hxu : x*U n<x-(q:ℝ) := by
      have hh := mul_le_mul_of_nonneg_left (hWb n) hdelta.le
      apply (mul_lt_mul_left hqm).mp
      nlinarith only [hc, hh]
    have hrbig : (q:ℝ)-1<(x-1)^2 := by
      have hs : 0<(x-1)*((x-1)-1) := mul_pos hr (by linarith)
      nlinarith only [hs, hx]
    have hj : d (n+1)+(q-1)^2=0 := by
      by_contra hh
      rcases lt_or_gt_of_ne hh with hj | hj
      · have hj' : d (n+1)+(q-1)^2≤-1 := by omega
        have hjR : (d (n+1):ℝ)+((q:ℝ)-1)^2≤-1 := by exact_mod_cast hj'
        have he := (hrec n).2
        have hl := mul_le_mul_of_nonneg_left hjR hr2.le
        have hp : 0≤x*(x-1)*U n := by positivity
        have hwx : 0<x*W n := by positivity
        nlinarith only [he, hl, hp, hwx, hrbig, hWb (n+1)]
      · have hj' : 1≤d (n+1)+(q-1)^2 := by omega
        have hjR : 1≤(d (n+1):ℝ)+((q:ℝ)-1)^2 := by exact_mod_cast hj'
        have he := (hrec n).1
        have hl := mul_le_mul_of_nonneg_left hjR hr.le
        nlinarith only [he, hl, hxu, hUb (n+1)]
    omega
  have hinv : ∀ n, 0≤U n ∧ x*((q:ℝ)-1)*U n<(x-(q:ℝ))*W n := by
    intro n
    induction n with
    | zero => exact hinit
    | succ n ih =>
      have hUn : 0≤U n := ih.1
      have hj := hforce n ih.1 ih.2
      have hjR : (d (n+1):ℝ)+((q:ℝ)-1)^2=0 := by exact_mod_cast (by omega : d (n+1)+(q-1)^2=0)
      have hu := (hrec n).1
      have hw := (hrec n).2
      rw [hjR] at hu hw
      simp only [mul_zero,sub_zero] at hu hw
      constructor
      · rw [hu]; positivity
      · rw [hu,hw]
        have hp := mul_pos hx0 (sub_pos.mpr ih.2)
        have he : 0≤(x-(q:ℝ))*x*(x-1)*U n := by positivity
        nlinarith only [hp, he]
  have hWpos n : 0<W n := by
    have hp : 0≤x*((q:ℝ)-1)*U n := by have := (hinv n).1; positivity
    exact pos_of_mul_pos_right (lt_of_le_of_lt hp (hinv n).2) hdelta.le
  have hgrowth n : 2*W n≤W (n+1) := by
    have hj := hforce n (hinv n).1 (hinv n).2
    have hjR : (d (n+1):ℝ)+((q:ℝ)-1)^2=0 := by exact_mod_cast (by omega : d (n+1)+(q-1)^2=0)
    have hw := (hrec n).2
    rw [hjR] at hw
    have hp : 0≤x*(x-1)*U n := by have := (hinv n).1; positivity
    have hxg := mul_nonneg (show 0≤x-2 by linarith) (hWpos n).le
    nlinarith only [hw, hp, hxg]
  have hlinear : ∀n:ℕ, ((n:ℝ)+1)*W 0≤W n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hgrowth n
      have hn := mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (hWpos 0).le
      push_cast
      nlinarith only [ih, hh, hn]
  obtain ⟨n,hn⟩ := exists_nat_gt (((q:ℝ)-1)/W 0)
  have hn' := (div_lt_iff₀ (hWpos 0)).mp hn
  nlinarith only [hn', hlinear n, hWb n, hWpos 0]

end ArithmeticTopology.PronicOrbitExclusion
#print axioms ArithmeticTopology.PronicOrbitExclusion.no_bounded_orbit
