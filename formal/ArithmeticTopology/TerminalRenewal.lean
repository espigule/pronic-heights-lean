import ArithmeticTopology.CentralWords
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
The unbounded-length part of the height-six terminal return construction.
All excursion and exit states below are actual integer-word iterates. The
compact paired-cone cover remains a separate finite geometric obligation.
-/
noncomputable section
namespace ArithmeticTopology.TerminalRenewal
open CentralWords

def radiusV (x : ℝ) : ℝ := 2 / (x-1)^2
def centerP (x : ℝ) : ℝ := -2 / (x-1)
def crossingLevel (x : ℝ) : ℝ := (2*x-4-2*radiusV x)/x^2
def coneLevel (x : ℝ) : ℝ := crossingLevel x / 3
def upperLevel (x : ℝ) : ℝ := (2*x-3)/x^2
def captureLevel (x : ℝ) : ℝ := (x-2-1/(x-1))/x^2
def wedgeWidth (x : ℝ) : ℝ := 1-1/(x-1)
def excursionA (x u : ℝ) (m : ℕ) : ℝ := x^m*u
def excursionC (x u w : ℝ) (m : ℕ) : ℝ := x^m*(w+((m:ℝ)+2)*u)

/-- The parabolic excursion follows the actual repeated digit -2. -/
theorem excursion_formula {x : ℝ} (hx : x-1 ≠ 0) (u w : ℝ) (m : ℕ) :
    run x (centerP x+u, radiusV x+w) (List.replicate m (-2)) =
      (centerP x+excursionA x u m,
       radiusV x+excursionC x u w m-2*excursionA x u m) := by
  rw [run_replicate x hx]
  apply Prod.ext
  all_goals dsimp [centerP,radiusV,excursionA,excursionC]
  all_goals norm_num
  all_goals ring

/-- The three two-digit exits retain their exact, nonasymptotic coordinates. -/
theorem exit_formula {x : ℝ} (hx : x-1 ≠ 0) (a c : ℝ) (j : ℤ) :
    run x (centerP x+a, radiusV x+c-2*a) [-1,-j-2] =
      (centerP x+x^2*a-x+j, radiusV x+x^2*c-2*x+j) := by
  apply Prod.ext <;> dsimp [run,step,centerP,radiusV]
    <;> push_cast <;> field_simp [hx] <;> ring

/-- A linear lower bound is enough to prove that every positive excursion
crosses a prescribed level; no bound on its stopping time is assumed. -/
theorem crossing_exists {x u w L : ℝ} (hx : 1 ≤ x) (hu : 0 < u) (hw : 0 ≤ w) :
    ∃ m : ℕ, L ≤ excursionC x u w m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (L/u)
  have hmu : L < (m:ℝ)*u := (div_lt_iff₀ hu).mp hm
  have hpow : 1 ≤ x^m := one_le_pow₀ hx
  have hn : (0:ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨m, ?_⟩
  dsimp [excursionC]
  have hnonneg : 0 ≤ w+((m:ℝ)+2)*u := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hpow hnonneg]

/-- A least crossing has the two inequalities used by every renewal exit.
The separate small-u hypothesis handles the first possible crossing. -/
theorem first_crossing {x u w L : ℝ} (hx : 1 < x) (hu : 0 < u)
    (hw : 0 ≤ w) (hwu : w ≤ u) (huL : u < L/3) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < excursionA x u m ∧
      L ≤ excursionC x u w m ∧
      excursionA x u m < x*L/3 ∧
      excursionC x u w m < x*L+excursionA x u m := by
  have hex := crossing_exists hx.le hu hw (L := L)
  let m := Nat.find hex
  have hc : L ≤ excursionC x u w m := Nat.find_spec hex
  have hprev : ∀ k < m, excursionC x u w k < L := by
    intro k hk
    exact lt_of_not_ge (Nat.find_min hex hk)
  have hm : 1 ≤ m := by
    by_contra hn
    have hz : m=0 := by omega
    rw [hz] at hc
    dsimp [excursionC] at hc
    norm_num at hc
    linarith
  have hmEq : m = (m-1)+1 := by omega
  have hpowm : x^m = x^(m-1)*x := by
    rw [← pow_succ]
    congr 1
  have hmcast : (m:ℝ) = ((m-1:ℕ):ℝ)+1 := by exact_mod_cast hmEq
  have hp := hprev (m-1) (by omega)
  have hrec : excursionC x u w m =
      x*excursionC x u w (m-1)+excursionA x u m := by
    dsimp [excursionC, excursionA]
    rw [hpowm,hmcast]
    ring
  have hap : 0 < excursionA x u m := by
    dsimp [excursionA]
    positivity
  have ha : excursionA x u m < x*L/3 := by
    by_cases hm1 : m=1
    · rw [hm1]
      dsimp [excursionA]
      norm_num
      nlinarith [mul_lt_mul_of_pos_left huL (by linarith : 0<x)]
    · have hm2 : 2 ≤ m := by omega
      have hmc : (1:ℝ) ≤ (m-1:ℕ) := by exact_mod_cast (show 1≤m-1 by omega)
      have hpow : 0 ≤ x^(m-1) := by positivity
      have hlow : 3*(x^(m-1)*u) ≤ excursionC x u w (m-1) := by
        dsimp [excursionC]
        nlinarith [mul_nonneg hpow (show 0 ≤ w+((m-1:ℕ):ℝ)*u-u by nlinarith)]
      have hscale : excursionA x u m = x*(x^(m-1)*u) := by
        dsimp [excursionA]
        rw [hpowm]
        ring
      rw [hscale]
      nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hlow hp) (by linarith : 0<x)]
  exact ⟨m,hm,hap,hc,ha,by nlinarith [mul_lt_mul_of_pos_left hp (by linarith : 0<x)]⟩

/-- Each renewal pair is produced by genuine admissible words and the two
available branches remain exactly one unit apart in both coordinates. -/
theorem renewal_words {x : ℝ} (hx : x-1 ≠ 0) (u w : ℝ) (m : ℕ) :
    let a := excursionA x u m
    let c := excursionC x u w m
    let un := x^2*a+(3-x)
    let wn := x^2*c+3-2*x
    let upper := List.replicate m (-2:ℤ) ++ [-1,-5]
    let lower := List.replicate m (-2:ℤ) ++ [-1,-4]
    Admissible upper ∧ Admissible lower ∧
      run x (centerP x+u,radiusV x+w) upper = (centerP x+un,radiusV x+wn) ∧
      run x (centerP x+u,radiusV x+w) lower =
        (centerP x+un-1,radiusV x+wn-1) := by
  dsimp only
  constructor
  · norm_num [Admissible,List.mem_replicate]
    intro d hd
    omega
  constructor
  · norm_num [Admissible,List.mem_replicate]
    intro d hd
    omega
  constructor
  · rw [run_append,excursion_formula hx]
    have hh := exit_formula hx (excursionA x u m) (excursionC x u w m) (3:ℤ)
    norm_num at hh
    rw [hh]
    congr 1 <;> ring
  · rw [run_append,excursion_formula hx]
    have hh := exit_formula hx (excursionA x u m) (excursionC x u w m) (2:ℤ)
    norm_num at hh
    rw [hh]
    congr 1 <;> ring

/-- Every capture and renewal suffix uses only height-six digits, and the
resulting true word has positive length. -/
theorem exit_words_admissible (m : ℕ) (j : ℤ) (hj : j=2 ∨ j=3 ∨ j=4) :
    Admissible (List.replicate m (-2) ++ [-1,-j-2]) ∧
      List.replicate m (-2) ++ [-1,-j-2] ≠ [] := by
  constructor
  · intro d hd
    simp only [List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with ⟨_,rfl⟩ | rfl | rfl
    · norm_num
    · norm_num
    · rcases hj with rfl | rfl | rfl <;> norm_num
  · simp

/-- Uniform numerical bounds at the entire terminal parameter interval. -/
theorem terminal_bounds {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    0 < crossingLevel x ∧ 1/28 < coneLevel x ∧
      x*crossingLevel x ≤ 1/3 ∧
      x*crossingLevel x/3 ≤ (x-2)/x^2 ∧
      x*crossingLevel x ≤ 1/x ∧ 0 < captureLevel x ∧
      wedgeWidth x ≤ 1/2 := by
  have hx : 0 < x := by linarith
  have hx2 : 0 < x^2 := by positivity
  have hr0 : 0 < x-1 := by linarith
  have hr2 : 0 < (x-1)^2 := by positivity
  have hB0 : 1/2 ≤ radiusV x := by
    rw [radiusV, le_div_iff₀ hr2]
    nlinarith [sq_nonneg (x-1)]
  have hB1 : radiusV x < 501/1000 := by
    rw [radiusV, div_lt_iff₀ hr2]
    nlinarith [sq_nonneg (x-(2999:ℝ)/1000)]
  have hN : 0 < 2*x-4-2*radiusV x := by linarith
  have hL : 0 < crossingLevel x := div_pos hN hx2
  have hLid : crossingLevel x*x^2 = 2*x-4-2*radiusV x := by
    dsimp [crossingLevel]
    field_simp [hx.ne']
  have hH : 1/28 < coneLevel x := by
    dsimp [coneLevel,crossingLevel]
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<3)]
    rw [lt_div_iff₀ hx2]
    nlinarith [sq_nonneg (x-3)]
  have hxL : x*crossingLevel x ≤ 1/3 := by
    have hb : 5*x-12 ≤ 6*radiusV x := by linarith
    apply (mul_le_mul_right hx).mp
    nlinarith
  have hxL2 : x*crossingLevel x/3 ≤ (x-2)/x^2 := by
    rw [le_div_iff₀ hx2]
    have hxB := mul_le_mul_of_nonneg_left hB0 hx.le
    have hfac : (x-1)*(x-3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith)
    have hmul : x*(crossingLevel x*x^2) = x*(2*x-4-2*radiusV x) := congrArg (fun z:ℝ => x*z) hLid
    nlinarith
  have hxL3 : x*crossingLevel x ≤ 1/x := by
    rw [le_div_iff₀ hx]
    nlinarith
  have hT : 0 < captureLevel x := by
    apply div_pos ?_ hx2
    have hinv : 1/(x-1) < 501/1000 := by
      rw [div_lt_iff₀ hr0]
      linarith
    linarith
  have hW : wedgeWidth x ≤ 1/2 := by
    have hinv : (1:ℝ)/2 ≤ 1/(x-1) := by
      rw [le_div_iff₀ hr0]
      linarith
    dsimp [wedgeWidth]
    linarith
  exact ⟨hL,hH,hxL,hxL2,hxL3,hT,hW⟩

/-- The large-sum wedge has an immediate legal return: one of the two
specific digits -6 and -5 sends its lower branch to the moving rectangle. -/
theorem fast_return {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 0 ≤ u) (huW : u ≤ wedgeWidth x)
    (hwu : w ≤ u)
    (hs : x*crossingLevel x ≤ u+w) :
    ∃ d : ℤ, (d = -6 ∨ d = -5) ∧
      |(step x (centerP x+u-1,radiusV x+w-1) d).1| ≤ 3/(x-1) ∧
      |(step x (centerP x+u-1,radiusV x+w-1) d).2| ≤ radiusV x := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hrne := hr0.ne'
  have hB : 1/2 ≤ radiusV x := by
    rw [radiusV,le_div_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  let P := centerP x+4-x+x*u
  let V := radiusV x+4-2*x+x*(u+w)
  have hid : step x (centerP x+u-1,radiusV x+w-1) (-6) = (P,V) := by
    apply Prod.ext <;> dsimp [P,V,step,centerP,radiusV]
      <;> norm_num <;> field_simp [hrne] <;> ring
  have hid5 : step x (centerP x+u-1,radiusV x+w-1) (-5) = (P-1,V-1) := by
    apply Prod.ext <;> dsimp [P,V,step,centerP,radiusV]
      <;> norm_num <;> field_simp [hrne] <;> ring
  have hP0 : -3/(x-1)+1 ≤ P := by
    have hxu : 0 ≤ x*u := mul_nonneg hx.le hu
    have hpos : 0 < 1/(x-1) := div_pos (by norm_num) hr0
    have he : P-(-3/(x-1)+1) = (3-x)+1/(x-1)+x*u := by
      dsimp [P,centerP]
      ring
    linarith
  simp only [neg_div] at hP0
  have hP1 : P ≤ 3/(x-1) := by
    have hum := mul_le_mul_of_nonneg_left huW hx.le
    have he : centerP x+4-x+x*wedgeWidth x-3/(x-1) =
        3*(x-3)/(x-1) := by
      dsimp [centerP,wedgeWidth]
      field_simp [hrne]
      ring
    have hneg : 3*(x-3)/(x-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le
    dsimp [P]
    linarith
  have hV0 : -radiusV x ≤ V := by
    have hsm := mul_le_mul_of_nonneg_left hs hx.le
    have he : x*(x*crossingLevel x) = 2*x-4-2*radiusV x := by
      dsimp [crossingLevel]
      field_simp [hx.ne']
      ring
    dsimp [V]
    linarith
  have hsum : x*(u+w) ≤ 2*x-3 := by
    have hsw : u+w ≤ 2*wedgeWidth x := by linarith
    have hsm := mul_le_mul_of_nonneg_left hsw hx.le
    have he : 2*x*wedgeWidth x-(2*x-3) = (x-3)/(x-1) := by
      dsimp [wedgeWidth]
      field_simp [hrne]
      ring
    have hneg : (x-3)/(x-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le
    nlinarith
  have hV1 : V ≤ radiusV x+1 := by dsimp [V]; linarith
  by_cases hv : V ≤ radiusV x
  · refine ⟨-6,Or.inl rfl,?_,?_⟩ <;> rw [hid] <;> simp only [abs_le]
    · exact ⟨by linarith,hP1⟩
    · exact ⟨hV0,hv⟩
  · refine ⟨-5,Or.inr rfl,?_,?_⟩ <;> rw [hid5] <;> simp only [abs_le]
    · exact ⟨by linarith,by linarith⟩
    · exact ⟨by linarith,by linarith⟩

/-- The actual least excursion reaches a uniformly bounded exit window. -/
theorem terminal_first_crossing {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 0 < u) (hw : 0 ≤ w) (hwu : w ≤ u) (huH : u < coneLevel x) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < excursionA x u m ∧
      crossingLevel x ≤ excursionC x u w m ∧
      excursionA x u m ≤ (x-2)/x^2 ∧
      excursionC x u w m < 1/x+excursionA x u m := by
  obtain ⟨m,hm,ha,hc,haL,hcL⟩ := first_crossing (by linarith : 1<x) hu hw hwu huH
  obtain ⟨_,_,_,hA,hC,_,_⟩ := terminal_bounds hl hr
  exact ⟨m,hm,ha,hc,haL.le.trans hA,lt_of_lt_of_le hcL (add_le_add_right hC _)⟩

/-- Crossing the low exit window is captured by one of two explicit
admissible two-digit words. -/
theorem low_capture {x a c : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (ha0 : 0 ≤ a) (ha1 : a ≤ (x-2)/x^2)
    (hc0 : crossingLevel x ≤ c) (hc1 : c ≤ upperLevel x) :
    ∃ j : ℤ, (j=4 ∨ j=3) ∧
      |(run x (centerP x+a,radiusV x+c-2*a) [-1,-j-2]).1| ≤ 3/(x-1) ∧
      |(run x (centerP x+a,radiusV x+c-2*a) [-1,-j-2]).2| ≤ radiusV x := by
  have hx : 0 < x := by linarith
  have hx2 : 0 < x^2 := by positivity
  have hr0 : 0 < x-1 := by linarith
  have hrne := hr0.ne'
  have hB : 1/2 ≤ radiusV x := by
    rw [radiusV,le_div_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  have ham : x^2*a ≤ x-2 := by
    have hh := (le_div_iff₀ hx2).mp ha1
    nlinarith
  have ha : 0 ≤ x^2*a := mul_nonneg hx2.le ha0
  have hL : x^2*crossingLevel x = 2*x-4-2*radiusV x := by
    dsimp [crossingLevel]
    field_simp [hx.ne']
  have hU : x^2*upperLevel x = 2*x-3 := by
    dsimp [upperLevel]
    field_simp [hx.ne']
  have hcL := mul_le_mul_of_nonneg_left hc0 hx2.le
  have hcU := mul_le_mul_of_nonneg_left hc1 hx2.le
  let P := centerP x+x^2*a-x+4
  let V := radiusV x+x^2*c-2*x+4
  have hP0 : -3/(x-1)+1 ≤ P := by
    have hinv : 0 < 1/(x-1) := div_pos (by norm_num) hr0
    have he : P-(-3/(x-1)+1) = 3-x+1/(x-1)+x^2*a := by
      dsimp [P,centerP]
      ring
    linarith
  simp only [neg_div] at hP0
  have hP1 : P ≤ 3/(x-1) := by
    have he : centerP x+2-3/(x-1) = (2*x-7)/(x-1) := by
      dsimp [centerP]
      field_simp [hrne]
      ring
    have hneg : (2*x-7)/(x-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le
    dsimp [P]
    linarith
  have hV0 : -radiusV x ≤ V := by dsimp [V]; linarith
  have hV1 : V ≤ radiusV x+1 := by dsimp [V]; linarith
  by_cases hv : V ≤ radiusV x
  · refine ⟨4,Or.inl rfl,?_,?_⟩ <;> rw [exit_formula hrne] <;> norm_num <;> rw [abs_le]
    · change -(3/(x-1)) ≤ P ∧ P ≤ 3/(x-1)
      exact ⟨by linarith,hP1⟩
    · change -radiusV x ≤ V ∧ V ≤ radiusV x
      exact ⟨hV0,hv⟩
  · refine ⟨3,Or.inr rfl,?_,?_⟩ <;> rw [exit_formula hrne] <;> norm_num <;> rw [abs_le]
    · change -(3/(x-1)) ≤ centerP x+x^2*a-x+3 ∧ centerP x+x^2*a-x+3 ≤ 3/(x-1)
      dsimp [P] at hP0 hP1
      constructor <;> linarith
    · dsimp [V] at hV0 hV1 hv
      constructor <;> linarith

/-- Above the low window, the remaining horizontal capture condition sends
the actual exit word [-1,-4] back to the moving rectangle. -/
theorem high_capture {x a c : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (ha0 : captureLevel x ≤ a) (ha1 : a ≤ (x-2)/x^2)
    (hc0 : upperLevel x < c) (hc1 : c < 1/x+a) :
      |(run x (centerP x+a,radiusV x+c-2*a) [-1,-4]).1| ≤ 3/(x-1) ∧
      |(run x (centerP x+a,radiusV x+c-2*a) [-1,-4]).2| ≤ radiusV x := by
  have hx : 0 < x := by linarith
  have hx2 : 0 < x^2 := by positivity
  have hr0 : 0 < x-1 := by linarith
  have hrne := hr0.ne'
  have hB : 1/2 ≤ radiusV x := by
    rw [radiusV,le_div_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  have ham : x^2*a ≤ x-2 := by
    have hh := (le_div_iff₀ hx2).mp ha1
    nlinarith
  have hT : x^2*captureLevel x = x-2-1/(x-1) := by
    dsimp [captureLevel]
    field_simp [hx.ne']
    ring
  have hU : x^2*upperLevel x = 2*x-3 := by
    dsimp [upperLevel]
    field_simp [hx.ne']
  have haT := mul_le_mul_of_nonneg_left ha0 hx2.le
  have hcU := mul_lt_mul_of_pos_left hc0 hx2
  have hcA := mul_lt_mul_of_pos_left hc1 hx2
  have hxinv : x^2*(1/x) = x := by field_simp [hx.ne']; ring
  have hpos : 0 < 1/(x-1) := div_pos (by norm_num) hr0
  have he := exit_formula hrne a c (2:ℤ)
  norm_num at he
  rw [he]
  simp only [abs_le]
  dsimp [centerP]
  simp only [div_eq_mul_inv] at *
  constructor
  · constructor <;> linarith
  · constructor <;> nlinarith

/-- In the noncaptured branch, the true two exit words produce a new wedge
pair and increase its positive horizontal displacement by at least x². -/
theorem renewed_wedge {x u w : ℝ} {m : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) (hu : 0 < u)
    (hc : upperLevel x < excursionC x u w m)
    (ha : excursionA x u m < captureLevel x)
    (hca : excursionC x u w m < 1/x+excursionA x u m) :
    let un := x^2*excursionA x u m+(3-x)
    let wn := x^2*excursionC x u w m+3-2*x
    0 < wn ∧ wn ≤ un ∧ un < wedgeWidth x ∧ x^2*u ≤ un := by
  have hx : 0 < x := by linarith
  have hx2 : 0 < x^2 := by positivity
  have hr0 : x-1 ≠ 0 := by linarith
  have hU : x^2*upperLevel x = 2*x-3 := by
    dsimp [upperLevel]
    field_simp [hx.ne']
  have hT : x^2*captureLevel x+(3-x) = wedgeWidth x := by
    dsimp [captureLevel,wedgeWidth]
    field_simp [hx.ne']
    ring
  have hmul := mul_lt_mul_of_pos_left hc hx2
  have hmul2 := mul_lt_mul_of_pos_left hca hx2
  have hmul3 := mul_lt_mul_of_pos_left ha hx2
  have hxinv : x^2*(1/x) = x := by field_simp [hx.ne']; ring
  have ha0 : u ≤ excursionA x u m := by
    dsimp [excursionA]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : 1≤x) : 1≤x^m) hu.le]
  dsimp only
  constructor
  · linarith
  constructor
  · nlinarith
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left ha0 hx2.le]

/-- Every small positive wedge has an actual finite excursion which either
returns to the closed moving rectangle or produces a larger adjacent pair.
This covers every phase of the renewal excursion; its length is unrestricted. -/
theorem small_wedge_dichotomy {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 0 < u) (hw : 0 ≤ w) (hwu : w ≤ u) (huH : u < coneLevel x) :
    ∃ m : ℕ, 1 ≤ m ∧
      ((∃ j : ℤ, (j=2 ∨ j=3 ∨ j=4) ∧
        |(run x (centerP x+u,radiusV x+w)
          (List.replicate m (-2) ++ [-1,-j-2])).1| ≤ 3/(x-1) ∧
        |(run x (centerP x+u,radiusV x+w)
          (List.replicate m (-2) ++ [-1,-j-2])).2| ≤ radiusV x) ∨
      (let un := x^2*excursionA x u m+(3-x)
       let wn := x^2*excursionC x u w m+3-2*x
       0 < wn ∧ wn ≤ un ∧ un < wedgeWidth x ∧ x^2*u ≤ un ∧
        run x (centerP x+u,radiusV x+w)
          (List.replicate m (-2) ++ [-1,-5]) = (centerP x+un,radiusV x+wn) ∧
        run x (centerP x+u,radiusV x+w)
          (List.replicate m (-2) ++ [-1,-4]) =
            (centerP x+un-1,radiusV x+wn-1))) := by
  have hx : x-1 ≠ 0 := by linarith
  obtain ⟨m,hm,ha,hc,ha1,hc1⟩ := terminal_first_crossing hl hr hu hw hwu huH
  refine ⟨m,hm,?_⟩
  by_cases hcU : excursionC x u w m ≤ upperLevel x
  · obtain ⟨j,hj,hP,hV⟩ := low_capture hl hr ha.le ha1 hc hcU
    apply Or.inl
    refine ⟨j,?_,?_,?_⟩
    · rcases hj with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rwa [run_append,excursion_formula hx]
    · rwa [run_append,excursion_formula hx]
  · have hcU' : upperLevel x < excursionC x u w m := lt_of_not_ge hcU
    by_cases haT : captureLevel x ≤ excursionA x u m
    · obtain ⟨hP,hV⟩ := high_capture hl hr haT ha1 hcU' hc1
      apply Or.inl
      refine ⟨2,Or.inl rfl,?_,?_⟩ <;>
        norm_num <;> rwa [run_append,excursion_formula hx]
    · have haT' : excursionA x u m < captureLevel x := lt_of_not_ge haT
      obtain ⟨hwn,hwu',hun,hgrow⟩ := renewed_wedge hl hr hu hcU' haT' hc1
      obtain ⟨_,_,hup,hlo⟩ := renewal_words hx u w m
      exact Or.inr ⟨hwn,hwu',hun,hgrow,hup,hlo⟩

/-- Positive renewal displacements cannot remain below the compact-cone
threshold forever. This is an exact unbounded-time termination argument. -/
theorem renewal_exhaustion {x H : ℝ} (hx : 2 ≤ x^2) (v : ℕ → ℝ)
    (hv : 0 < v 0) (hstep : ∀ n, x^2*v n ≤ v (n+1)) :
    ∃ n : ℕ, H ≤ v n := by
  have hlow : ∀ n : ℕ, ((n:ℝ)+1)*v 0 ≤ v n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have hvn : 0 ≤ v n := by nlinarith
      have hdouble := mul_le_mul_of_nonneg_right hx hvn
      have hnstep := hstep n
      push_cast
      nlinarith
  obtain ⟨n,hn⟩ := exists_nat_gt (H/v 0)
  have hnv : H < (n:ℝ)*v 0 := (div_lt_iff₀ hv).mp hn
  exact ⟨n,by nlinarith [hlow n]⟩

/-- An infinite sequence of the actual renewal words must reach the compact
cone threshold. The geometric-growth inequality is derived from the digit
iteration, rather than supplied as a hypothesis. -/
theorem actual_renewal_exhaustion {x : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (s : ℕ → ℝ × ℝ) (lengths : ℕ → ℕ) (hs : 0 < (s 0).1)
    (hwords : ∀ n, run x (centerP x+(s n).1,radiusV x+(s n).2)
      (List.replicate (lengths n) (-2) ++ [-1,-5]) =
        (centerP x+(s (n+1)).1,radiusV x+(s (n+1)).2)) :
    ∃ n : ℕ, coneLevel x ≤ (s n).1 := by
  have hx : x-1 ≠ 0 := by linarith
  have hx2 : 2 ≤ x^2 := by nlinarith
  have hrec : ∀ n, (s (n+1)).1 = x^2*(x^(lengths n)*(s n).1)+(3-x) := by
    intro n
    obtain ⟨_,_,hu,_⟩ := renewal_words hx (s n).1 (s n).2 (lengths n)
    have hh := congrArg Prod.fst ((hwords n).symm.trans hu)
    dsimp [excursionA] at hh
    linarith
  have hpos : ∀ n, 0 < (s n).1 := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [hrec]
      have hh : 0 < x^2*(x^(lengths n)*(s n).1) := by positivity
      linarith
  apply renewal_exhaustion hx2 (fun n => (s n).1) hs
  intro n
  rw [hrec]
  have hp : 1 ≤ x^(lengths n) := one_le_pow₀ (by linarith)
  have hh := mul_le_mul_of_nonneg_right hp (hpos n).le
  have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg x)
  nlinarith

end ArithmeticTopology.TerminalRenewal

#print axioms ArithmeticTopology.TerminalRenewal.excursion_formula
#print axioms ArithmeticTopology.TerminalRenewal.exit_formula
#print axioms ArithmeticTopology.TerminalRenewal.crossing_exists
#print axioms ArithmeticTopology.TerminalRenewal.first_crossing
#print axioms ArithmeticTopology.TerminalRenewal.renewal_words
#print axioms ArithmeticTopology.TerminalRenewal.exit_words_admissible
#print axioms ArithmeticTopology.TerminalRenewal.terminal_bounds
#print axioms ArithmeticTopology.TerminalRenewal.fast_return
#print axioms ArithmeticTopology.TerminalRenewal.terminal_first_crossing
#print axioms ArithmeticTopology.TerminalRenewal.low_capture
#print axioms ArithmeticTopology.TerminalRenewal.high_capture
#print axioms ArithmeticTopology.TerminalRenewal.renewed_wedge
#print axioms ArithmeticTopology.TerminalRenewal.small_wedge_dichotomy
#print axioms ArithmeticTopology.TerminalRenewal.renewal_exhaustion
#print axioms ArithmeticTopology.TerminalRenewal.actual_renewal_exhaustion
