import ArithmeticTopology.CentralWords
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.IntervalCases

/-! An elementary jet proof of the gap immediately below the exceptional
height-two endpoint. No Jensen formula is used. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithmeticTopology.HeightTwoSmallGap

private theorem square_le_twice_pow {x : ℝ} (hx : (19:ℝ)/10≤x) (n : ℕ) :
    (n:ℝ)^2≤2*x^n := by
  have hx0 : 0≤x := by linarith
  have hmain : ∀ m : ℕ, ((m:ℝ)+3)^2≤2*x^(m+3) := by
    intro m
    induction m with
    | zero =>
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤19/10) hx 3
      norm_num at hp ⊢
      linarith
    | succ m ih =>
      have hm : (0:ℝ)≤m := Nat.cast_nonneg m
      have hs : 0≤(m:ℝ)*(7*(m:ℝ)+24) := by positivity
      have hratio : ((m:ℝ)+4)^2≤(16/9:ℝ)*((m:ℝ)+3)^2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right (show (16/9:ℝ)≤x by linarith)
        (sq_nonneg ((m:ℝ)+3))
      have hi := mul_le_mul_of_nonneg_left ih hx0
      have he : x^(m+1+3)=x*x^(m+3) := by
        rw [show m+1+3=(m+3)+1 by omega,pow_succ]
        ring
      push_cast
      rw [he]
      nlinarith
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · norm_num
    · norm_num; linarith
    · have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤19/10) hx 2
      norm_num at hp ⊢
      linarith
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.add_comm,Nat.cast_add] using hmain m

/-- The exact marked height-two orbit cannot remain bounded for any
39/20≤x<2. This includes the reciprocal interval(1/2,51/100]. -/
theorem no_bounded_orbit {x : ℝ} (hl : (39:ℝ)/20≤x) (hr : x<2)
    (s : ℕ→ℝ×ℝ) (d : ℕ→ℤ) (hs : s 0=(1,1))
    (hb : ∀ n, |(s n).1|≤2/(x-1) ∧ |(s n).2|≤2/(x-1)^2)
    (hd : ∀ n, |d n|≤2)
    (ht : ∀ n, s (n+1)=CentralWords.step x (s n) (d n)) : False := by
  have hx0 : 0<x := by linarith
  have hR : 0<x-1 := by linarith
  have hx19 : 0≤x-19/10 := by linarith
  have hx32 : 0≤x-3/2 := by linarith
  have hR2 : 0<(x-1)^2 := sq_pos_of_pos hR
  have hV : 2/(x-1)^2≤(9:ℝ)/4 := by
    apply (div_le_iff₀ hR2).mpr
    nlinarith only [hl, sq_nonneg (x-39/20)]
  have hdR n : -(2:ℝ)≤d n ∧ (d n:ℝ)≤2 := by
    exact_mod_cast abs_le.mp (hd n)
  have he1 : s 1=(x-(d 0:ℝ),2*x-(d 0:ℝ)) := by
    simpa [hs,CentralWords.step,two_mul] using ht 0
  have hd0 : d 0=2 := by
    by_contra hh
    have hdi : d 0≤1 := by have := (abs_le.mp (hd 0)).2; omega
    have hdiR : (d 0:ℝ)≤1 := by exact_mod_cast hdi
    have hv := (abs_le.mp (hb 1).2).2
    rw [he1] at hv
    dsimp at hv
    linarith only [hv, hV, hl, hdiR]
  have he2 : s 2=(x^2-2*x-(d 1:ℝ),3*x^2-4*x-(d 1:ℝ)) := by
    rw [ht 1,he1,hd0]
    apply Prod.ext <;> dsimp [CentralWords.step] <;> norm_num <;> ring
  have hd1 : d 1=2 := by
    by_contra hh
    have hdi : d 1≤1 := by have := (abs_le.mp (hd 1)).2; omega
    have hdiR : (d 1:ℝ)≤1 := by exact_mod_cast hdi
    have hv := (abs_le.mp (hb 2).2).2
    rw [he2] at hv
    dsimp at hv
    nlinarith only [hv, hV, hl, hdiR, sq_nonneg (x-39/20)]
  let E := 2-x
  let B := 3*x^3-4*x^2+x+2
  let U : ℕ→ℝ := fun n => (x-1)*(s (n+2)).1+2
  let W : ℕ→ℝ := fun n => (x-1)^2*(s (n+2)).2-2
  have hE : 0<E := by dsimp [E]; linarith
  have hEup : E≤1/20 := by dsimp [E]; linarith
  have hB : 10≤B := by
    have hp : 0≤(x-19/10)*(3*x^2+17/10*x+423/100) := by positivity
    dsimp [B]
    nlinarith only [hp]
  have hsmall : x*E*(x+1)≤3/10 ∧ 3/10<x-1 := by
    have hxe : x*E≤1/10 := by
      have hh := mul_le_mul (by linarith : x≤2) hEup hE.le (by norm_num : (0:ℝ)≤2)
      norm_num at hh
      exact hh
    have he := mul_le_mul hxe (by linarith : x+1≤3) (by linarith : 0≤x+1) (by norm_num : (0:ℝ)≤1/10)
    constructor <;> nlinarith only [he, hl]
  have hUb n : 0≤U n ∧ U n≤4 := by
    have hp := abs_le.mp (hb (n+2)).1
    have hlo := (div_le_iff₀ hR).mp (show (-2)/(x-1)≤(s (n+2)).1 by simpa only [neg_div] using hp.1)
    have hhi := (le_div_iff₀ hR).mp hp.2
    dsimp [U]
    constructor <;> nlinarith only [hlo, hhi]
  have hWb n : -4≤W n := by
    have hp := (abs_le.mp (hb (n+2)).2).1
    have hlo := (div_le_iff₀ hR2).mp (show (-2)/(x-1)^2≤(s (n+2)).2 by simpa only [neg_div] using hp)
    dsimp [W]
    nlinarith only [hlo]
  have hU0 : U 0=E^2*(x+1) := by
    dsimp [U,E]
    rw [he2,hd1]
    norm_num
    ring
  have hW0 : W 0=-E*B := by
    dsimp [W,E,B]
    rw [he2,hd1]
    norm_num
    ring
  have hrec n :
      U (n+1)=x*U n-(x-1)*((d (n+2):ℝ)+2) ∧
      W (n+1)=x*W n+x*(x-1)*U n-(x-1)^2*((d (n+2):ℝ)+2) := by
    dsimp [U,W]
    rw [show n+1+2=(n+2)+1 by omega,ht (n+2)]
    dsimp [CentralWords.step]
    constructor <;> ring
  have hformula : ∀ n,
      U n=x^n*E^2*(x+1) ∧
      W n=x^n*(-E*B+(n:ℝ)*(x-1)*E^2*(x+1)) := by
    intro n
    induction n with
    | zero => simpa using And.intro hU0 hW0
    | succ n ih =>
      have hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
      have hxp : 0<x^n := pow_pos hx0 n
      have hnp := square_le_twice_pow (by linarith : (19:ℝ)/10≤x) n
      have hnp' := mul_le_mul_of_nonneg_right hnp (show 0≤E^2*(x+1) by positivity)
      have hnE0 : 0≤(n:ℝ)*E := mul_nonneg hn0 hE.le
      have hnE : (n:ℝ)*E≤2 := by
        have hh := (hUb n).2
        rw [ih.1] at hh
        have hp : 0≤((n:ℝ)*E)^2*(x-1) := by positivity
        nlinarith only [hh, hp, hnp', hnE0]
      have hRprod : 0≤(x-1)*(x+1) ∧ (x-1)*(x+1)≤3 := by
        constructor
        · positivity
        · nlinarith [mul_nonneg (by linarith : 0≤2-x) (by linarith : 0≤2+x)]
      have hprod := mul_le_mul hnE hRprod.2 hRprod.1 (by norm_num : (0:ℝ)≤2)
      have hw : W n≤-4*(x^n*E) := by
        have hh : -B+(n:ℝ)*E*(x-1)*(x+1)≤-4 := by nlinarith only [hB, hprod]
        have he := mul_le_mul_of_nonneg_left hh (mul_nonneg hxp.le hE.le)
        rw [ih.2]
        nlinarith only [he]
      have hxE : x^n*E≤1 := by nlinarith only [hw, hWb n]
      have hxu : x*U n<x-1 := by
        have he := mul_le_mul_of_nonneg_right hxE (show 0≤x*E*(x+1) by positivity)
        rw [ih.1]
        have he' : x*(x^n*E^2*(x+1))≤x*E*(x+1) := by
          calc
            _ = (x^n*E)*(x*E*(x+1)) := by ring
            _ ≤ _ := by simpa only [one_mul] using he
        exact lt_of_le_of_lt he' (lt_of_le_of_lt hsmall.1 hsmall.2)
      have hj0 : d (n+2)=-2 := by
        by_contra hh
        have hlow : (-2:ℤ)≤d (n+2) := (abs_le.mp (hd (n+2))).1
        have hj : (-1:ℤ)≤d (n+2) := by omega
        have hjR : 1≤(d (n+2):ℝ)+2 := by exact_mod_cast (by omega : 1≤d (n+2)+2)
        have he := mul_le_mul_of_nonneg_left hjR hR.le
        have hu := (hrec n).1
        nlinarith only [he, hu, hxu, (hUb (n+1)).1]
      have hrec' := hrec n
      rw [hj0] at hrec'
      norm_num at hrec'
      constructor
      · rw [hrec'.1,ih.1,pow_succ]
        ring
      · rw [hrec'.2,ih.1,ih.2,pow_succ]
        push_cast
        ring
  have hgrowth : ∀ n : ℕ, (n:ℝ)/2+1≤x^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0:ℝ)≤n := Nat.cast_nonneg n
      have hm := mul_le_mul_of_nonneg_left ih hx0.le
      have hp : 0≤(x-3/2)*((n:ℝ)/2+1) := by positivity
      rw [pow_succ]
      push_cast
      nlinarith only [hm, hp, hn]
  have hE2 : 0<E^2*(x+1) := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (8/(E^2*(x+1)))
  have hn' := (div_lt_iff₀ hE2).mp hn
  have hh := mul_le_mul_of_nonneg_right (hgrowth n) hE2.le
  have hu := (hUb n).2
  rw [(hformula n).1] at hu
  have hnn : 4<((n:ℝ)/2+1)*(E^2*(x+1)) := by
    generalize E^2*(x+1)=D at hE2 hn' ⊢
    nlinarith only [hn', hE2]
  have hu' : x^n*(E^2*(x+1))≤4 := by simpa only [mul_assoc] using hu
  exact (not_lt_of_ge hu') (lt_of_lt_of_le hnn hh)

end ArithmeticTopology.HeightTwoSmallGap
#print axioms ArithmeticTopology.HeightTwoSmallGap.no_bounded_orbit
