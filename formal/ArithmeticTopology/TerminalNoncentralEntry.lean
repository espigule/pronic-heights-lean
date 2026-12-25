import ArithmeticTopology.TerminalEntry

/-! Concrete noncentral entry words at the first terminal scale. -/
noncomputable section
namespace ArithmeticTopology.TerminalNoncentralEntry
open CentralWords TerminalWedge TerminalRenewal

/-- The second excursion is the iteration of its displayed legal word. -/
theorem excursion_formula (x : ℝ) (hx : x-1 ≠ 0) (M k : ℕ) (hM : 2 ≤ M) :
    run x (1,1) (baseWord M ++ List.replicate k (-2)) =
      (-2/(x-1)+x^k*qOffset x M,
       2/(x-1)^2+x^k*(sOffset x M+(k:ℝ)*qOffset x M)) := by
  rw [run_append,baseWord_formula x hx M hM,run_replicate x hx]
  norm_num
  constructor; ring

/-- All digits of a second excursion belong to the actual height-six alphabet. -/
theorem excursion_admissible (M k : ℕ) :
    Admissible (baseWord M ++ List.replicate k (-2)) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact baseWord_admissible M d hd
  · have he : d = -2 := List.eq_of_mem_replicate hd
    subst d
    norm_num

private theorem offset_sign {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3)
    (ha : aParam x M < x/5) : qOffset x M < 0 := by
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have ha1 : aParam x M-1 < 0 := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd ha1) (by linarith)

private theorem excursion_offset_bound {x : ℝ} {M k : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 2 ≤ M)
    (ha : aParam x M < x/5) (hk : k ≤ M) :
    -(x/(4*(x-1))) ≤ x^k*qOffset x M := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hq := offset_sign hl hr ha
  have hp : x^k ≤ x^M := pow_le_pow_right₀ (by linarith) hk
  have hlow : x^M*qOffset x M ≤ x^k*qOffset x M :=
    mul_le_mul_of_nonpos_right hp hq.le
  have hid : x^M*qOffset x M = x*aParam x M*(aParam x M-1)/(x-1) := by
    have hpow : x^M = x^(M-1)*x := by rw [← pow_succ]; congr 1; omega
    rw [hpow]
    dsimp [qOffset,aParam]
    ring
  apply le_trans _ hlow
  rw [hid]
  rw [show -(x/(4*(x-1))) = (-x/4)/(x-1) by field_simp]
  apply (div_le_div_iff_of_pos_right hr0).mpr
  nlinarith [mul_nonneg hx.le (sq_nonneg (aParam x M-1/2))]

private theorem descending_terminal_sign {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (ha : aParam x M < x/5) (hal : 1/2 ≤ aParam x M) :
    sOffset x M+(M:ℝ)*qOffset x M < 0 := by
  have hr0 : 0 < x-1 := by linarith
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have he := TerminalEntry.scale_error_small hl hr hM ha
  have he' : (M:ℝ)*delta x < (x-1)/1000 := by
    have hh := (div_lt_iff₀ hr0).mp he
    linarith
  have hmc : (17:ℝ) ≤ M := by exact_mod_cast hM
  let b := -2*x*(x-1)+delta x*((2*(M:ℝ)-1)*(x-1)-1)
  have hb : b < 0 := by
    have hm := mul_lt_mul_of_pos_right he' hr0
    dsimp [b]
    nlinarith [mul_pos hd hr0, sq_nonneg (x-1)]
  have hid : sOffset x M+(M:ℝ)*qOffset x M =
      (delta x*(2-x)/2+(aParam x M-1/2)*b)/(x-1)^2 := by
    dsimp [sOffset,qOffset,b]
    field_simp [hr0.ne']
    ring
  rw [hid]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hr0)
  have hp : (aParam x M-1/2)*b ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hb.le
  have hn : delta x*(2-x) < 0 := mul_neg_of_pos_of_neg hd (by linarith)
  linarith

private theorem initial_vertical_lower {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (hal : 1/5 ≤ aParam x M) (ha : aParam x M < x/5) :
    -(x/(5*(x-1))) < sOffset x M := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have hmc : (17:ℝ) ≤ M := by exact_mod_cast hM
  have ha0 : 0 < aParam x M := by linarith
  have ha1 : 0 < 1-aParam x M := by linarith
  have hm0 : 0 ≤ (M:ℝ)-1 := by linarith
  have he1 : 0 ≤ ((M:ℝ)-1)*delta x*aParam x M/(x-1) := by positivity
  have he2 : 0 < delta x*(1-aParam x M)/(x-1)^2 := by positivity
  have ht : -(x/(5*(x-1))) < x*(1-2*aParam x M)/(x-1) := by
    rw [show -(x/(5*(x-1))) = (-x/5)/(x-1) by field_simp]
    apply (div_lt_div_iff_of_pos_right hr0).mpr
    nlinarith
  dsimp [sOffset]
  linarith

/-- In the descending phase an actual legal prefix of at most M copies of
-2 after the base word enters the closed moving rectangle. -/
theorem descending_entry {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (ha : aParam x M < x/5) (hal : 1/2 ≤ aParam x M) :
    ∃ k : ℕ, k ≤ M ∧ Admissible (baseWord M ++ List.replicate k (-2)) ∧
      rectangle x (run x (1,1) (baseWord M ++ List.replicate k (-2))) := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hq := offset_sign hl hr ha
  have hterminal := descending_terminal_sign hl hr hM ha hal
  have hex : ∃ k : ℕ, sOffset x M+(k:ℝ)*qOffset x M ≤ 0 := ⟨M,hterminal.le⟩
  let k := Nat.find hex
  have hk : sOffset x M+(k:ℝ)*qOffset x M ≤ 0 := Nat.find_spec hex
  have hkM : k ≤ M := Nat.find_min' hex hterminal.le
  have hqk := excursion_offset_bound hl hr (by omega : 2 ≤ M) ha hkM
  have hsk0 : x^k*(sOffset x M+(k:ℝ)*qOffset x M) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.le k) hk
  have hsklower : -(x/(4*(x-1))) ≤ x^k*(sOffset x M+(k:ℝ)*qOffset x M) := by
    by_cases hk0 : k = 0
    · have hs := initial_vertical_lower hl hr hM (by linarith) ha
      have hdiv : x/(5*(x-1)) ≤ x/(4*(x-1)) :=
        div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
      simp only [hk0,pow_zero,Nat.cast_zero,zero_mul,add_zero,one_mul]
      linarith
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hprev : 0 < sOffset x M+((k-1:ℕ):ℝ)*qOffset x M :=
        lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
      have hkc : (k:ℝ) = ((k-1:ℕ):ℝ)+1 := by
        have hn : k = (k-1)+1 := by omega
        exact_mod_cast hn
      have hdif : x^k*qOffset x M < x^k*(sOffset x M+(k:ℝ)*qOffset x M) := by
        have hp := mul_pos (pow_pos hx k) hprev
        rw [hkc]
        nlinarith
      exact le_trans hqk hdif.le
  have hqk0 : x^k*qOffset x M < 0 := mul_neg_of_pos_of_neg (pow_pos hx k) hq
  have hPlower : -(3/(x-1)) ≤ -2/(x-1)-x/(4*(x-1)) := by
    apply (le_of_sub_nonneg ?_)
    have he : (-2/(x-1)-x/(4*(x-1)))-(-(3/(x-1))) = (4-x)/(4*(x-1)) := by
      field_simp
      ring
    rw [he]
    exact div_nonneg (by linarith) (by positivity)
  have hVlower : -(2/(x-1)^2) ≤ 2/(x-1)^2-x/(4*(x-1)) := by
    have hn : 0 ≤ 16-x*(x-1) := by nlinarith
    apply le_of_sub_nonneg
    have he : (2/(x-1)^2-x/(4*(x-1)))-(-(2/(x-1)^2)) =
        (16-x*(x-1))/(4*(x-1)^2) := by
      field_simp
      ring
    rw [he]
    positivity
  refine ⟨k,hkM,excursion_admissible M k,?_⟩
  rw [excursion_formula x hr0.ne' M k (by omega)]
  dsimp [rectangle,radiusV]
  constructor
  · rw [abs_le]
    constructor
    · linarith
    · have hp : 0 < 3/(x-1) := by positivity
      have hn : -2/(x-1) < 0 := div_neg_of_neg_of_pos (by norm_num) hr0
      linarith
  · rw [abs_le]
    constructor <;> linarith

/-- The combined vertical phase along the actual second excursion. -/
def phase (x : ℝ) (M k : ℕ) : ℝ :=
  x^k*(sOffset x M+((k:ℝ)+2)*qOffset x M)

private theorem phase_recurrence (x : ℝ) (M k : ℕ) :
    phase x M (k+1) = x*(phase x M k+x^k*qOffset x M) := by
  dsimp [phase]
  rw [pow_succ]
  push_cast
  ring

private theorem early_offset_bound {x : ℝ} {M k : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 2 ≤ M)
    (ha : aParam x M < x/5) (hk : k ≤ M-2) :
    -(1/(4*x*(x-1))) ≤ x^k*qOffset x M := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hq := offset_sign hl hr ha
  have hp : x^k ≤ x^(M-2) := pow_le_pow_right₀ (by linarith) hk
  have hlow := mul_le_mul_of_nonpos_right hp hq.le
  have hid : x^(M-2)*qOffset x M =
      aParam x M*(aParam x M-1)/(x*(x-1)) := by
    have hpow : x^(M-1) = x^(M-2)*x := by rw [← pow_succ]; congr 1; omega
    dsimp [qOffset,aParam]
    rw [hpow]
    field_simp [hx.ne']
    ring
  apply le_trans _ hlow
  rw [hid, show -(1/(4*x*(x-1))) = (-1/4)/(x*(x-1)) by field_simp; ring]
  apply (div_le_div_iff_of_pos_right (mul_pos hx hr0)).mpr
  nlinarith [sq_nonneg (aParam x M-1/2)]

private theorem phase_last_formula {x : ℝ} {M : ℕ}
    (hx : x ≠ 0) (hr : x-1 ≠ 0) (hM : 2 ≤ M) :
    phase x M (M-2) = aParam x M*(1-aParam x M*x)/(x*(x-1)^2)
      -tParam x M/x^2*(3/2-delta x*((M:ℝ)-1/2)/(x-1)) := by
  have hpow1 : x^(M-1) = x^(M-2)*x := by rw [← pow_succ]; congr 1; omega
  have hpow2 : x^M = x^(M-2)*x^2 := by rw [← pow_add]; congr 1; omega
  have hcast : ((M-2:ℕ):ℝ) = (M:ℝ)-2 := by rw [Nat.cast_sub hM]; norm_num
  dsimp [phase,sOffset,qOffset,aParam,tParam]
  rw [hpow1,hpow2,hcast]
  dsimp [delta]
  field_simp [hx,hr]
  ring

private theorem crossing_upper {x : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    crossingLevel x ≤ 1/9 ∧ x*crossingLevel x ≤ upperLevel x := by
  have hx : 0 < x := by linarith
  have hx2 : 0 < x^2 := by positivity
  have hr0 : 0 < x-1 := by linarith
  have hB : 1/2 ≤ radiusV x := by
    rw [radiusV,le_div_iff₀ (sq_pos_of_pos hr0)]
    nlinarith
  have hL : crossingLevel x*x^2 = 2*x-4-2*radiusV x := by
    dsimp [crossingLevel]
    field_simp [hx.ne']
  have hU : upperLevel x*x^2 = 2*x-3 := by
    dsimp [upperLevel]
    field_simp [hx.ne']
  constructor
  · apply (mul_le_mul_right hx2).mp
    have hp : 0 ≤ (x-3)*(x-15) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    nlinarith
  · apply (mul_le_mul_right hx2).mp
    have hp : (2*x-1)*(x-3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hb := mul_le_mul_of_nonneg_left hB hx.le
    have he := congrArg (fun y : ℝ => x*y) hL
    nlinarith

private theorem phase_last_lower {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (hal : 1/5 ≤ aParam x M) (hau : aParam x M ≤ 1/2)
    (ha : aParam x M < x/5) (hT : tParam x M ≤ -4/5) :
    crossingLevel x ≤ phase x M (M-2) := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have hmc : (17:ℝ) ≤ M := by exact_mod_cast hM
  have he := TerminalEntry.scale_error_small hl hr hM ha
  have hE0 : 0 ≤ delta x*((M:ℝ)-1/2)/(x-1) := by
    apply div_nonneg _ hr0.le
    exact mul_nonneg hd.le (by linarith)
  have hE1 : delta x*((M:ℝ)-1/2)/(x-1) < 1/1000 := by
    have hh : delta x*((M:ℝ)-1/2)/(x-1) ≤ (M:ℝ)*delta x/(x-1) := by
      apply (div_le_div_iff_of_pos_right hr0).mpr
      nlinarith
    exact hh.trans_lt he
  have hfirst : -(21:ℝ)/1000 <
      aParam x M*(1-aParam x M*x)/(x*(x-1)^2) := by
    have hprod : 0 ≤ (1/2-aParam x M)*(x*(aParam x M+1/2)-1) := by
      apply mul_nonneg (by linarith)
      have hb := mul_le_mul_of_nonneg_left hal hx.le
      nlinarith
    have hnum : (2-x)/4 ≤ aParam x M*(1-aParam x M*x) := by nlinarith
    have hr2 : (1999:ℝ)/1000^1 ≤ x-1 := by norm_num; linarith
    have hr2' : ((1999:ℝ)/1000)^2 ≤ (x-1)^2 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num at hr2 ⊢; exact hr2) 2
    have hden := mul_le_mul hl hr2' (by positivity : (0:ℝ) ≤ ((1999:ℝ)/1000)^2) hx.le
    apply (lt_div_iff₀ (mul_pos hx (sq_pos_of_pos hr0))).mpr
    nlinarith
  have hsecond : (4:ℝ)/5*(1499/1000)/9 ≤
      -tParam x M/x^2*(3/2-delta x*((M:ℝ)-1/2)/(x-1)) := by
    have ht0 : 0 ≤ -tParam x M := by linarith
    have ht : (4:ℝ)/45 ≤ -tParam x M/x^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hx)).mpr
      nlinarith
    have hp := mul_le_mul ht (show (1499:ℝ)/1000 ≤
      3/2-delta x*((M:ℝ)-1/2)/(x-1) by linarith) (by norm_num) (by positivity : 0 ≤ -tParam x M/x^2)
    nlinarith
  rw [phase_last_formula hx.ne' hr0.ne' (by omega)]
  have hL := (crossing_upper hl hr.le).1
  simp only [neg_div,neg_mul] at hsecond
  linarith

private theorem negative_low_capture {x a c : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (ha0 : -(1/(4*x*(x-1))) ≤ a) (ha1 : a ≤ 0)
    (hc0 : crossingLevel x ≤ c) (hc1 : c ≤ upperLevel x) :
    ∃ j : ℤ, (j=4 ∨ j=3) ∧
      rectangle x (run x (centerP x+a,radiusV x+c-2*a) [-1,-j-2]) := by
  have hx : 0 < x := by linarith
  have hx2 : 0 < x^2 := by positivity
  have hr0 : 0 < x-1 := by linarith
  have hB : 1/2 ≤ radiusV x := by
    rw [radiusV,le_div_iff₀ (sq_pos_of_pos hr0)]
    nlinarith
  have ha : x^2*a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx2.le ha1
  have hal : -(x/(4*(x-1))) ≤ x^2*a := by
    have hh := mul_le_mul_of_nonneg_left ha0 hx2.le
    have he : x^2 * -(1/(4*x*(x-1))) = -(x/(4*(x-1))) := by field_simp; ring
    rwa [he] at hh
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
  have hPl : -(3/(x-1))+1 ≤ P := by
    have he : centerP x-x/(4*(x-1))-x+4-(-(3/(x-1))+1) =
        (4-x)/(4*(x-1))+(3-x) := by
      dsimp [centerP]
      field_simp
      ring
    have hp : 0 ≤ (4-x)/(4*(x-1)) := div_nonneg (by linarith) (by positivity)
    dsimp [P]
    linarith
  have hPu : P ≤ 3/(x-1) := by
    have he : centerP x-x+4-3/(x-1) = (-x^2+5*x-9)/(x-1) := by
      dsimp [centerP]
      field_simp
      ring
    have hn : (-x^2+5*x-9)/(x-1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x-5/2)]) hr0.le
    dsimp [P]
    linarith
  have hVl : -radiusV x ≤ V := by dsimp [V]; linarith
  have hVu : V ≤ radiusV x+1 := by dsimp [V]; linarith
  by_cases hv : V ≤ radiusV x
  · refine ⟨4,Or.inl rfl,?_⟩
    rw [exit_formula hr0.ne']
    norm_num
    change |P| ≤ 3/(x-1) ∧ |V| ≤ radiusV x
    exact ⟨abs_le.mpr ⟨by linarith,hPu⟩,abs_le.mpr ⟨hVl,hv⟩⟩
  · refine ⟨3,Or.inr rfl,?_⟩
    rw [exit_formula hr0.ne']
    norm_num
    change |centerP x+x^2*a-x+3| ≤ 3/(x-1) ∧
      |radiusV x+x^2*c-2*x+3| ≤ radiusV x
    dsimp [P] at hPl hPu
    dsimp [V] at hVl hVu hv
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Every low initial outer phase has an actual first crossing and one of
its two legal two-digit suffixes lands in the moving rectangle. -/
theorem outer_low_entry {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (hal : 1/5 ≤ aParam x M) (hau : aParam x M ≤ 1/2)
    (ha : aParam x M < x/5) (hT : tParam x M ≤ -4/5)
    (hc0 : phase x M 0 ≤ upperLevel x) :
    ∃ ds : List ℤ, Admissible ds ∧ rectangle x (run x (1,1) ds) := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hq := offset_sign hl hr ha
  have hlast := phase_last_lower hl hr hM hal hau ha hT
  have hex : ∃ k : ℕ, crossingLevel x ≤ phase x M k := ⟨M-2,hlast⟩
  let k := Nat.find hex
  have hk : crossingLevel x ≤ phase x M k := Nat.find_spec hex
  have hkM : k ≤ M-2 := Nat.find_min' hex hlast
  have hkU : phase x M k ≤ upperLevel x := by
    by_cases hz : k=0
    · simpa [hz] using hc0
    · have hprev : phase x M (k-1) < crossingLevel x :=
        lt_of_not_ge (Nat.find_min hex (show k-1<k by omega))
      have hqneg : x^(k-1)*qOffset x M < 0 := mul_neg_of_pos_of_neg (pow_pos hx _) hq
      have hkEq : k=(k-1)+1 := by omega
      rw [hkEq,phase_recurrence]
      have hm := mul_lt_mul_of_pos_left hprev hx
      have hn := mul_neg_of_pos_of_neg hx hqneg
      have hu := (crossing_upper hl hr.le).2
      nlinarith
  obtain ⟨j,hj,hcap⟩ := negative_low_capture hl hr.le
    (early_offset_bound hl hr (by omega) ha hkM)
    (mul_neg_of_pos_of_neg (pow_pos hx k) hq).le hk hkU
  let ds := (baseWord M ++ List.replicate k (-2)) ++ [-1,-j-2]
  refine ⟨ds,?_,?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact excursion_admissible M k d hd
    · rcases hj with rfl | rfl
      all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      all_goals rcases hd with rfl | rfl <;> norm_num
  · dsimp only [ds]
    rw [run_append,excursion_formula x hr0.ne' M k (by omega)]
    have he : (-(2:ℝ)/(x-1)+x^k*qOffset x M,
        2/(x-1)^2+x^k*(sOffset x M+(k:ℝ)*qOffset x M)) =
        (centerP x+x^k*qOffset x M,
         radiusV x+phase x M k-2*(x^k*qOffset x M)) := by
      apply Prod.ext <;> dsimp [centerP,radiusV,phase]; ring
    rw [he]
    exact hcap

end ArithmeticTopology.TerminalNoncentralEntry

#print axioms ArithmeticTopology.TerminalNoncentralEntry.excursion_formula
#print axioms ArithmeticTopology.TerminalNoncentralEntry.excursion_admissible
#print axioms ArithmeticTopology.TerminalNoncentralEntry.descending_entry
#print axioms ArithmeticTopology.TerminalNoncentralEntry.outer_low_entry
