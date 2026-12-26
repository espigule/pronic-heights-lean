import Gaps.Build

/-!
# The conclusion from the data of a height

The data of a height (`Checks`) satisfy the assumptions of `Data` and of `Data.Init`. Hence the height has
infinitely many gaps (`Checks.split`).
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

theorem starts_of_pre {ps : List ℕ} {b : ℕ → ℤ} (h : ∀ j ≤ ps.length, b j = pre H ps j) :
    Starts (dig H b 0) ps := by
  rw [starts_iff]
  intro j hj
  simp only [dig]
  rw [h (j + 0 + 1) (by omega), Nat.add_zero]
  simp only [pre]
  rw [List.getD_eq_getElem _ _ hj]; ring

namespace Checks

variable (C : Checks H)

theorem m0_pos : (0 : ℝ) < C.m0n / C.md := by
  have h := C.kk
  simp only [Num.kOk, Bool.and_eq_true, Nat.blt_eq] at h
  have h1 : (0 : ℝ) < C.md := by exact_mod_cast h.1.1.1.1
  have h2 : (0 : ℝ) < C.m0n := by exact_mod_cast C.hm0
  positivity

theorem τ_pos : 0 < C.τ := C.hα0.trans_le C.hατ

theorem X_nonneg : 0 ≤ XM (2 * H) C.τ := by
  have h1 := C.τ_pos
  have h2 := C.hτ1
  unfold XM; push_cast
  exact div_nonneg (by positivity) (by linarith)

theorem hK (a : ℕ → ℤ) (ha : Bdd H a) (hp : ∀ j ≤ C.n₀, a j = pre H C.ps j) (s : ℝ) (hs : s ∈ Icc C.α C.τ) :
    (C.m0n / C.md : ℝ) ≤ K a s ∧ K a s ≤ C.m1n / C.md := by
  have hU : (0 : ℝ) ≤ C.Nk.U := Nat.cast_nonneg _
  have h1 : C.Nk.Ok 0 0 s := Num.ok_of_valid C.kv
    (C.kt1.trans (mul_le_mul_of_nonneg_right hs.1 hU)) ((mul_le_mul_of_nonneg_right hs.2 hU).trans C.kt2)
    (by simp) (by simp)
  exact h1.kOk_sound C.kB C.kk ha (starts_of_pre (by rw [C.hn]; exact hp))

/-- The frame of a height. -/
def frame : Frame H where
  α := C.α
  τ := C.τ
  n₀ := C.n₀
  P := pre H C.ps
  m₀ := C.m0n / C.md
  m₁ := C.m1n / C.md
  err := C.err
  ρ := C.ρ
  σ := C.σ
  hH := C.hH
  hα := C.hα0
  hατ := C.hατ
  hτ := C.hτ1
  hm := C.m0_pos
  hP := rfl
  hK := C.hK
  herr := fun i hi => by
    have h1 := C.X_nonneg
    have h2 := C.hτ1
    have h3 := C.hα0
    have h4 := C.m0_pos
    refine herr_of (by positivity) (div_nonneg h1 (by linarith)) (by positivity) C.τ_pos.le C.hτT C.hTn
      C.herr hi
  hρ := C.hρ
  hρ1 := C.hρ1
  hρ2 := C.hρ2
  hov := C.hov

theorem U_pos : (0 : ℝ) < C.Nc.U := by
  have h := C.cv
  simp only [Num.valid, Bool.and_eq_true, Nat.blt_eq] at h
  exact_mod_cast (by omega : 0 < C.Nc.U)

theorem θ_nonneg : 0 ≤ C.θ := by
  have h1 := C.hθ
  have h2 := C.hρ2
  have h3 := C.hρ
  have h4 := C.hτ1
  have h5 := C.hl
  have h6 := C.hα0
  have h7 : 0 ≤ C.σ := by
    have : 0 ≤ 2 * (2 * (H : ℝ) / (1 - C.τ) ^ 2 * C.ρ) := by positivity
    linarith
  have h8 : 0 < C.l := by linarith
  have : 0 ≤ C.σ / C.l ^ (C.fc + C.mc) := by positivity
  linarith

/-- The fixed-point data for the patterns are valid at every point of `[l, r']`. -/
theorem okc {t : ℝ} (ht : t ∈ Icc C.l C.r') : C.Nc.Ok C.θ C.err t :=
  Num.ok_of_valid C.cv (C.ct1.trans (mul_le_mul_of_nonneg_right ht.1 C.U_pos.le))
    ((mul_le_mul_of_nonneg_right ht.2 C.U_pos.le).trans C.ct2) C.cθ C.cε

theorem dig_c {g : ℕ → ℤ} : Dig (2 * H) g ↔ Dig C.Nc.B g := by
  rw [C.cB]; push_cast; exact Iff.rfl

theorem dig_s {g : ℕ → ℤ} : Dig (2 * H) g ↔ Dig C.Ns.B g := by
  rw [C.sB]; push_cast; exact Iff.rfl

theorem cost {t : ℝ} (ht : t ∈ Icc C.l C.r') {g b : ℕ → ℤ} {c : ℤ} {ω : ℝ} (hg : Dig (2 * H) g)
    (hb : Dig (2 * H) b) (hT : ∀ k ≤ C.fc + C.mc, W (S g k) t ≤ C.θ) (hc : 1 ≤ c) (hω : |ω| ≤ C.err)
    (hW : W b t = c + W g t + ω) : (C.par.D0 / C.Nc.U : ℝ) ≤ M b t - M g t :=
  (C.okc ht).cost_sound C.θ_nonneg C.ccost (le_of_eq (mul_div_cancel₀ _ C.U_pos.ne')) (C.dig_c.1 hg)
    (C.dig_c.1 hb) hT hc hω hW

/-- The data of a height. -/
def data : Data H where
  toFrame := C.frame
  l := C.l
  r := C.r
  r' := C.r'
  δ := C.δ
  θ := C.θ
  Δ₀ := C.par.D0 / C.Nc.U
  Lmin := C.par.Lmin / C.Nc.U
  Lmax := C.par.Lmax / C.Nc.U
  μ₁ := 1 - C.par.mlo / C.Nc.U
  μ₂ := C.par.mhi / C.Nc.U - 1
  ν₁ := C.ν₁
  ν₂ := C.ν₂
  Φ := C.Φ
  η := C.η
  lev := C.lev
  D := C.fc + C.mc
  N := C.N
  Pat := Pat C.pats
  hl := C.hl
  hr := C.hr
  hrr := C.hrr
  hσ := ⟨lt_of_le_of_lt (by
    have h1 := C.hρ
    have h2 := C.hτ1
    positivity) C.hρ2, C.hσ1⟩
  hδ := C.hδ
  hδ1 := C.hδ1
  hδ2 := C.hδ2
  hδ3 := C.hδ3
  hN := C.hN
  hDN := C.hDN
  hθ := C.hθ
  hθ1 := C.hθ1
  hsmall := ⟨C.J, C.hsmall⟩
  herr0 := C.herr0
  hL := by
    have h := C.csep
    have h := h.1
    simp only [Num.parOk, Bool.and_eq_true, Nat.blt_eq] at h
    have h1 : (0 : ℝ) < C.par.Lmin := by exact_mod_cast h.1.2
    exact div_pos h1 C.U_pos
  hLe := C.hLe
  hν := C.hν
  hν1 := by rw [sub_sub_cancel]; exact C.hν1
  hμ1 := by
    have := C.U_pos
    have : (0 : ℝ) ≤ C.par.mlo / C.Nc.U := by positivity
    linarith
  hν2 := by rw [add_sub_cancel]; exact C.hν2
  hΦ := C.hΦ
  hΦ1 := C.hΦ1
  hΦ0 := C.hΦ0
  hη := fun i hi v v' h1 h2 h3 h4 => by
    have h5 := C.U_pos
    have h6 := C.m0_pos
    have h7 : 0 < C.l := by linarith [C.hl, C.hρ, C.hα0]
    have h8 : v ≤ C.T := by linarith [C.hr, C.hρ, C.hτT]
    exact hη_of (div_nonneg (by positivity) h6.le) h7 C.hTn C.hκ C.hη C.hη0 hi h1 h8 h3 h4
  pat_pos := fun g s hP => by
    obtain ⟨h1, q, hq, h2⟩ := hP
    refine ⟨h1, ?_⟩
    have h3 := List.all_eq_true.1 C.hpats q hq
    rw [Nat.blt_eq] at h3
    cases q with
    | nil => simp at h3
    | cons d u =>
      have h4 := (Num.Pat.split h1 h2).1
      simp only [List.headD_cons] at h3
      omega
  cost := fun t ht g b c ω hg hb hT hc hω hW => C.cost ht hg hb hT hc hω hW
  sep := fun t ht g g' s ω hg hg' hT hT' hP hs hω0 hω hW => by
    have hU := C.U_pos
    have hc : ∀ (k : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω : ℝ), 1 ≤ k → 1 ≤ c → Dig C.Nc.B b → 0 ≤ ω → ω ≤ C.err →
        W b t = c + W (S g k) t - ω → (C.par.D0 / C.Nc.U : ℝ) ≤ M b t - M (S g k) t := by
      intro k c b ω hk hc hb hω0 hω hW
      exact C.cost ht (hg.shift k) (C.dig_c.2 hb) (fun j _ => by rw [S_S]; exact hT _ (by omega)) hc
        (ω := -ω) (by rw [abs_neg, abs_of_nonneg hω0]; exact hω) (by rw [hW]; ring)
    have h := (C.okc ht).sep_sound (Δ₀ := C.par.D0 / C.Nc.U) (Lmin := C.par.Lmin / C.Nc.U)
      (Lmax := C.par.Lmax / C.Nc.U) (μ₁ := 1 - C.par.mlo / C.Nc.U) (μ₂ := C.par.mhi / C.Nc.U - 1) C.csep
      (le_of_eq (mul_div_cancel₀ _ hU.ne').symm) (by rw [sub_sub_cancel, div_mul_cancel₀ _ hU.ne'])
      (by rw [add_sub_cancel, div_mul_cancel₀ _ hU.ne']) (le_of_eq (mul_div_cancel₀ _ hU.ne'))
      (le_of_eq (mul_div_cancel₀ _ hU.ne').symm)
      (by have : (0 : ℝ) ≤ C.par.mlo / C.Nc.U := by positivity
          linarith)
      (by have : (0 : ℝ) ≤ C.par.mhi / C.Nc.U := by positivity
          linarith)
      (C.dig_c.1 hg) hT (C.dig_c.1 hg') hT' hc (C.hlev.trans hs) hP hω0 hω hW
    refine ⟨h.1, h.2.1, fun k c b ω' e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_⟩
    exact h.2.2 k c b ω' e h1 h2 h3 h4 (C.dig_c.1 h5) h6 h7 h8 h9 h10
  land := fun t ht g g' s ω hg hg' hT hT' hP hs hlast hω0 hω hW =>
    (C.okc ht).land_sound C.hrps C.cland (C.dig_c.1 hg) hT (C.dig_c.1 hg') hT' (C.hlev.trans hs) hP hlast
      hω0 hω hW

theorem Us_pos : (0 : ℝ) < C.Ns.U := by
  have h := C.sv
  simp only [Num.valid, Bool.and_eq_true, Nat.blt_eq] at h
  exact_mod_cast (by omega : 0 < C.Ns.U)

theorem l_mem : C.l ∈ Ioo (0 : ℝ) 1 := by
  have h1 := C.hl
  have h2 := C.hρ
  have h3 := C.hα0
  have h4 := C.hr
  have h5 := C.hτ1
  have h6 := C.data.r_le
  have h7 : C.r ≤ C.r' := h6
  exact ⟨by linarith, by linarith [C.hlr]⟩

/-- The fixed-point data for the start are valid at `l`. -/
theorem oks : C.Ns.Ok 0 0 C.l := Num.ok_of_valid C.sv C.st1 C.st2 (by simp) (by simp)

/-- The state after the first digits. -/
theorem state : ((C.w1n : ℝ) ≤ C.Ns.U * Wt H (pre H C.ps) C.l C.n₀ ∧
    C.Ns.U * Wt H (pre H C.ps) C.l C.n₀ ≤ C.w2n) ∧ (C.y1n : ℝ) ≤ C.Ns.U * Mt H (pre H C.ps) C.l C.n₀ ∧
      C.Ns.U * Mt H (pre H C.ps) C.l C.n₀ ≤ C.y2n := by
  obtain ⟨h0, h1⟩ := C.l_mem
  have hP : Bdd H (pre H C.ps) := pre_bdd C.hH fun d hd => Nat.le_of_ble_eq_true (List.all_eq_true.1 C.hps d hd)
  obtain ⟨e1, e2⟩ := weight_zero hP rfl h0 h1
  have w0 : Wt H (pre H C.ps) C.l 0 = 1 + H * C.l / (1 - C.l) := by
    rw [Wt, e1, pow_zero, div_one]; ring
  have m0 : Mt H (pre H C.ps) C.l 0 = H * C.l / (1 - C.l) ^ 2 := by
    rw [Mt, e2, pow_zero, div_one]; push_cast; ring
  obtain ⟨X1, X2, Y1, Y2, h2, h3, h4, h5, h6⟩ := C.oks.runP_sound hP (k := 0) (starts_pre' C.ps)
    (by rw [w0]; exact C.ha1) (by rw [w0]; exact C.ha2) (by rw [m0]; exact C.hb1) (by rw [m0]; exact C.hb2)
    C.sstate
  rw [Nat.zero_add, C.hn] at h3 h4 h5 h6
  simp only [Num.within, Bool.and_eq_true, Nat.ble_eq] at h2
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h2
  exact ⟨⟨le_trans (by exact_mod_cast k1) h3, h4.trans (by exact_mod_cast k2)⟩,
    le_trans (by exact_mod_cast k3) h5, h6.trans (by exact_mod_cast k4)⟩

/-- The numerical data of the first tip. -/
theorem init : C.data.Init C.ps (Wt H (pre H C.ps) C.l C.n₀) (Mt H (pre H C.ps) C.l C.n₀)
    (C.w1n / C.Ns.U) (C.w2n / C.Ns.U) (C.y1n / C.Ns.U) (C.y2n / C.Ns.U) (C.MU / C.Ns.U) C.ε₁ C.ε₂ := by
  have hU := C.Us_pos
  obtain ⟨h0, h1⟩ := C.l_mem
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := C.state
  have hk := C.oks
  obtain ⟨p1, p2⟩ := pre_state (H := H) (ps := C.ps) h0
  rw [C.hn] at p1 p2
  exact {
    hn := C.hn.symm
    hP := rfl
    hps := fun d hd => Nat.le_of_ble_eq_true (List.all_eq_true.1 C.hps d hd)
    hn1 := by rw [C.hn]; exact C.hn1
    hw := p1
    hm := p2
    w1 := by rw [div_le_iff₀ hU]; linarith
    w2 := by rw [le_div_iff₀ hU]; linarith
    m1 := by rw [div_le_iff₀ hU]; linarith
    m2 := by rw [le_div_iff₀ hU]; linarith
    w0 := by positivity
    y0 := by positivity
    h1 := C.i1
    h2 := C.i2
    h3 := C.i3
    he := C.i4
    hlr := C.hlr
    hε₁ := C.hε₁
    hε₂ := C.hε₂
    forced := fun g hg hW hM => by
      have h2 : _ ≤ W g C.l - (1 + H * C.l / (1 - C.l)) ∧ _ := abs_le.1 hW
      have h3 : _ ≤ M g C.l - H * C.l / (1 - C.l) ^ 2 ∧ _ := abs_le.1 hM
      have k1 := mul_le_mul_of_nonneg_left (by linarith [h2.1] : 1 + H * C.l / (1 - C.l) - C.ε₂ ≤ W g C.l) hU.le
      have k2 := mul_le_mul_of_nonneg_left (by linarith [h2.2] : W g C.l ≤ 1 + H * C.l / (1 - C.l) + C.ε₂) hU.le
      have k3 := mul_le_mul_of_nonneg_left (by linarith [h3.1] : H * C.l / (1 - C.l) ^ 2 - C.ε₁ ≤ M g C.l) hU.le
      have k4 := mul_le_mul_of_nonneg_left (by linarith [h3.2] : M g C.l ≤ H * C.l / (1 - C.l) ^ 2 + C.ε₁) hU.le
      exact hk.run_sound (C.dig_s.1 hg) ⟨C.hA1.trans k1, k2.trans C.hA2, C.hB1.trans k3, k4.trans C.hB2⟩ C.srun
    left := fun g hg h2 h3 => by
      by_contra hcon
      rw [not_lt] at hcon
      have k1 := mul_le_mul_of_nonneg_left h2 hU.le
      have k2 := mul_le_mul_of_nonneg_left h3 hU.le
      have k3 := mul_le_mul_of_nonneg_left hcon hU.le
      rw [mul_sub, mul_div_cancel₀ _ hU.ne'] at k1
      rw [mul_div_cancel₀ _ hU.ne'] at k2
      rw [mul_add, mul_div_cancel₀ _ hU.ne'] at k3
      exact hk.not_dead C.Fd (C.dig_s.1 hg) C.sleft ⟨C.hXa.trans k1, k2,
        by simpa using mul_nonneg hU.le (M_nonneg hg h0), k3.trans C.hYb⟩
    right := fun g hg h2 => by
      obtain ⟨q, hq, h3⟩ := List.any_eq_true.1 C.sright
      have h4 := hk.up q hq g (C.dig_s.1 hg)
      have h5 : ((q.1 * C.w2n + q.2 : ℕ) : ℝ) ≤ C.MU := by exact_mod_cast Nat.le_of_ble_eq_true h3
      push_cast at h5
      have k2 : C.Ns.U * W g C.l ≤ C.Ns.U * (C.w2n / C.Ns.U) := mul_le_mul_of_nonneg_left h2 hU.le
      rw [mul_div_cancel₀ _ hU.ne'] at k2
      have k3 := mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg (α := ℝ) q.1)
      change M g C.l ≤ _
      rw [le_div_iff₀ hU]; linarith
    dist := C.i5
    start := C.i6
    pat := fun v hv g hg hT h2 h3 => by
      have hUc := C.U_pos.le
      exact (C.okc hv).closes_sound C.hrps (C.dig_c.1 hg) hT (n := 0) (rw := []) rfl (by simp [Starts])
        (by rw [S_zero]; exact C.hXc.trans (mul_le_mul_of_nonneg_left h2 hUc))
        (by rw [S_zero]; exact (mul_le_mul_of_nonneg_left h3 hUc).trans C.hXd) C.spat }

/-- **Theorem E for a height with a complete set of data.** -/
theorem split (C : Checks H) : Spec.RealTracesSplit H := C.init.split

end Checks

end

end Pronic.Gaps
