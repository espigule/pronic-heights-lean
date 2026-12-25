import ArithmeticTopology.TerminalRenewal

/-! Actual renewal inequalities on the enlarged height-six parameter band. -/
noncomputable section
namespace ArithmeticTopology.CompactBandRenewal
open CentralWords TerminalRenewal

/-- Uniform numerical bounds at the entire terminal parameter interval. -/
theorem terminal_bounds {x : ℝ} (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3) :
    0 < crossingLevel x ∧ 0 < coneLevel x ∧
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
  have hB1 : radiusV x < 2/3 := by
    rw [radiusV, div_lt_iff₀ hr2]
    nlinarith [sq_nonneg (x-(137:ℝ)/50)]
  have hN : 0 < 2*x-4-2*radiusV x := by linarith
  have hL : 0 < crossingLevel x := div_pos hN hx2
  have hLid : crossingLevel x*x^2 = 2*x-4-2*radiusV x := by
    dsimp [crossingLevel]
    field_simp [hx.ne']
  have hH : 0 < coneLevel x := div_pos hL (by norm_num)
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
    have hinv : 1/(x-1) < 3/5 := by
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
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3)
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
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3)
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
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3)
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
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3)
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
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3) (hu : 0 < u)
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
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3)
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


end ArithmeticTopology.CompactBandRenewal
#print axioms ArithmeticTopology.CompactBandRenewal.terminal_bounds
#print axioms ArithmeticTopology.CompactBandRenewal.fast_return
#print axioms ArithmeticTopology.CompactBandRenewal.terminal_first_crossing
#print axioms ArithmeticTopology.CompactBandRenewal.low_capture
#print axioms ArithmeticTopology.CompactBandRenewal.high_capture
#print axioms ArithmeticTopology.CompactBandRenewal.renewed_wedge
#print axioms ArithmeticTopology.CompactBandRenewal.small_wedge_dichotomy
