import Gaps.Below

/-!
# From finite computations to Theorem E

`Checks H` lists all data of a height: digits, fixed-point numbers, rational constants, the results of the
finite computations and the inequalities between the constants. The conclusions are `Checks.split` (infinitely
many components, `Gaps/Split.lean`) and `Checks.gaps` (the position of the gaps, `Gaps/LeastZero.lean`).
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

/-! ### Two estimates for all degrees `i > n` -/

theorem cube_pow_le {T : ℝ} (hT0 : 0 ≤ T) {n : ℕ} (hT : ((n : ℝ) + 2) ^ 3 * T ≤ (n + 1) ^ 3) {i : ℕ}
    (hi : n < i) : (i : ℝ) ^ 3 * T ^ i ≤ ((n : ℝ) + 1) ^ 3 * T ^ (n + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = n + 1 + j := ⟨i - (n + 1), by omega⟩
  clear hi
  induction j with
  | zero => push_cast; simp
  | succ j ih =>
    refine le_trans ?_ ih
    have h1 : ((n + 1 + (j + 1) : ℕ) : ℝ) ^ 3 * T ≤ ((n + 1 + j : ℕ) : ℝ) ^ 3 := by
      -- the ratio decreases
      set x : ℝ := (n : ℝ) + 1 with hx
      set y : ℝ := ((n + 1 + j : ℕ) : ℝ) with hy
      have hx1 : 1 ≤ x := by rw [hx]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hxy : x ≤ y := by rw [hx, hy]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      have e : ((n + 1 + (j + 1) : ℕ) : ℝ) = y + 1 := by rw [hy]; push_cast; ring
      have h2 : (x + 1) ^ 3 * T ≤ x ^ 3 := by rw [hx]; convert hT using 3; ring
      rw [e]
      have h3 : (y + 1) * x ≤ y * (x + 1) := by linarith
      have h4 : ((y + 1) * x) ^ 3 ≤ (y * (x + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
      have h5 : x ^ 3 * ((y + 1) ^ 3 * T) ≤ x ^ 3 * y ^ 3 := by
        calc x ^ 3 * ((y + 1) ^ 3 * T) = ((y + 1) * x) ^ 3 * T := by ring
          _ ≤ (y * (x + 1)) ^ 3 * T := mul_le_mul_of_nonneg_right h4 hT0
          _ = y ^ 3 * ((x + 1) ^ 3 * T) := by ring
          _ ≤ y ^ 3 * x ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_left h5 (by positivity)
    calc ((n + 1 + (j + 1) : ℕ) : ℝ) ^ 3 * T ^ (n + 1 + (j + 1))
        = ((n + 1 + (j + 1) : ℕ) : ℝ) ^ 3 * T * T ^ (n + 1 + j) := by
          rw [← Nat.add_assoc (n + 1) j 1, pow_succ]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (pow_nonneg hT0 _)

theorem herr_of {C Y Z τ T e : ℝ} (hC : 0 ≤ C) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) {n : ℕ}
    (hT : ((n : ℝ) + 2) ^ 3 * T ≤ (n + 1) ^ 3)
    (he : C * ((Y + Z) ^ 2 * (((n : ℝ) + 1) ^ 3 * T ^ (n + 1))) ≤ e) {i : ℕ} (hi : n < i) :
    C * (i * (Y + i * Z) ^ 2 * τ ^ i) ≤ e := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hC) he
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have h1 : Y + i * Z ≤ i * (Y + Z) := by nlinarith
  have h2 : (Y + i * Z) ^ 2 ≤ (i * (Y + Z)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : τ ^ i ≤ T ^ i := pow_le_pow_left₀ hτ0 hτ i
  have h4 := cube_pow_le (hτ0.trans hτ) hT hi
  calc (i : ℝ) * (Y + i * Z) ^ 2 * τ ^ i ≤ i * (i * (Y + Z)) ^ 2 * T ^ i := by gcongr
    _ = (Y + Z) ^ 2 * ((i : ℝ) ^ 3 * T ^ i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

theorem hη_of {C l T κ η : ℝ} (hC : 0 ≤ C) (hl : 0 < l) {n : ℕ}
    (hT : ((n : ℝ) + 2) ^ 3 * T ≤ (n + 1) ^ 3) (hκ : ((n : ℝ) + 1) ^ 3 * T ^ (n + 1) * C / l ≤ κ)
    (hη : 1 ≤ η * (1 - κ)) (hη0 : 0 ≤ η) {i : ℕ} (hi : n < i) {v v' : ℝ} (hlv : l ≤ v) (hvT : v ≤ T)
    (hvv : v ≤ v') (hd : v' - v ≤ v ^ i * C) : v' ^ i ≤ η * v ^ i := by
  have hv0 : 0 < v := hl.trans_le hlv
  have hv0' : 0 < v' := hv0.trans_le hvv
  have hT0 : 0 ≤ T := hv0.le.trans hvT
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  -- the relative distance
  have h1 : (i : ℝ) * ((v' - v) / v') ≤ κ := by
    have h2 : (v' - v) / v' ≤ T ^ i * C / l := by
      refine div_le_div₀ (by positivity) (hd.trans ?_) hl (hlv.trans hvv)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv0.le hvT i) hC
    have h3 : (i : ℝ) ≤ (i : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (i : ℝ) ^ 2 := one_le_pow₀ hi1
      nlinarith
    calc (i : ℝ) * ((v' - v) / v') ≤ i * (T ^ i * C / l) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ (i : ℝ) ^ 3 * (T ^ i * C / l) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (i : ℝ) ^ 3 * T ^ i * (C / l) := by ring
      _ ≤ ((n : ℝ) + 1) ^ 3 * T ^ (n + 1) * (C / l) :=
        mul_le_mul_of_nonneg_right (cube_pow_le hT0 hT hi) (by positivity)
      _ = ((n : ℝ) + 1) ^ 3 * T ^ (n + 1) * C / l := by ring
      _ ≤ κ := hκ
  -- Bernoulli's inequality
  have h2 : 1 + (i : ℝ) * (-((v' - v) / v')) ≤ (1 + -((v' - v) / v')) ^ i := by
    refine one_add_mul_le_pow ?_ i
    have : (v' - v) / v' ≤ 1 := by rw [div_le_one hv0']; linarith
    linarith
  have h3 : 1 + -((v' - v) / v') = v / v' := by field_ring
  rw [h3, div_pow] at h2
  have h4 : 1 - κ ≤ v ^ i / v' ^ i := by linarith
  rw [le_div_iff₀ (pow_pos hv0' i)] at h4
  calc v' ^ i ≤ η * (1 - κ) * v' ^ i := le_mul_of_one_le_left (pow_nonneg hv0'.le i) hη
    _ = η * ((1 - κ) * v' ^ i) := by ring
    _ ≤ η * v ^ i := mul_le_mul_of_nonneg_left h4 hη0

/-! ### The data of a height -/

/-- The data of a height, the results of its finite computations, and the inequalities between its constants. -/
structure Checks (H : ℕ) where
  /-- the first digits of the first tip, and their number -/
  ps : List ℕ
  n₀ : ℕ
  /-- the patterns, and the reversed patterns -/
  pats : List (List ℕ)
  rps : List (List ℕ)
  /-- fixed-point numbers: for the second derivative, for the patterns, and at the point `l` -/
  Nk : Num
  Nc : Num
  Ns : Num
  par : Par
  /-- bounds for the second derivative -/
  Z : ℕ
  m0n : ℕ
  m1n : ℕ
  md : ℕ
  /-- depths and sizes of the computations -/
  Fc : ℕ
  cmax : ℕ
  fc : ℕ
  mc : ℕ
  lev : ℕ
  lim : ℕ
  Fl : ℕ
  Fr : ℕ
  Fd : ℕ
  Fp : ℕ
  /-- intervals at the point `l` -/
  A1 : ℕ
  A2 : ℕ
  B1 : ℕ
  B2 : ℕ
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  w1n : ℕ
  w2n : ℕ
  y1n : ℕ
  y2n : ℕ
  Xa : ℕ
  Yb : ℕ
  MU : ℕ
  Xc : ℕ
  Xd : ℕ
  /-- for the region below `l`: the first digits and the later ones, the fixed-point numbers for the second
  derivative, intervals at `l`, bounds for the later digits, and the cover -/
  ps₀ : List ℕ
  ps₁ : List ℕ
  Nb : Num
  Zb : ℕ
  m0b : ℕ
  m1b : ℕ
  mdb : ℕ
  c1 : ℕ
  c2 : ℕ
  d1 : ℕ
  d2 : ℕ
  Fb : ℕ
  gb : ℕ
  Cb : ℕ
  Nt : Num
  Ft : ℕ
  s₀ : ℕ
  tiles : List ℕ
  /-- the constants -/
  α : ℝ
  τ : ℝ
  T : ℝ
  ρ : ℝ
  σ : ℝ
  err : ℝ
  l : ℝ
  r : ℝ
  r' : ℝ
  δ : ℝ
  θ : ℝ
  ν₁ : ℝ
  ν₂ : ℝ
  Φ : ℝ
  η : ℝ
  κ : ℝ
  ε₁ : ℝ
  ε₂ : ℝ
  ζ : ℝ
  e₁ : ℝ
  e₂ : ℝ
  N : ℕ
  J : ℕ
  -- digits and patterns
  hH : 1 ≤ H
  hn : ps.length = n₀
  hn1 : 1 ≤ n₀
  hps : ps.all (fun d => Nat.ble d (2 * H)) = true
  hpats : pats.all (fun q => Nat.blt 0 (q.headD 0)) = true
  hrps : rps = pats.map List.reverse
  hlev : 2 ≤ lev
  -- the finite computations
  kv : Nk.valid = true
  kB : Nk.B = 2 * H
  kk : Nk.kOk H Z m0n m1n md ps = true
  cv : Nc.valid = true
  cB : Nc.B = 2 * H
  ccost : Nc.costAll Fc par.D0 cmax fc mc = true
  csep : Num.SepPats Nc par pats
  cland : Num.LandPats Nc pats rps lev lim Fl
  sv : Ns.valid = true
  sB : Ns.B = 2 * H
  srun : Ns.run Fr ps A1 A2 B1 B2 = true
  sstate : Ns.runP (Num.within w1n w2n y1n y2n) ps a1 a2 b1 b2 = true
  sleft : Ns.dead Fd Xa w2n 0 Yb = true
  sright : Ns.Up.any (fun q => Nat.ble (q.1 * w2n + q.2) MU) = true
  spat : Nc.closes rps lev lim Fp 0 [] Xc Xd = true
  -- the interval of the frame
  hα0 : 0 < α
  hατ : α ≤ τ
  hτ1 : τ < 1
  kt1 : (Nk.t1 : ℝ) ≤ α * Nk.U
  kt2 : τ * Nk.U ≤ Nk.t2
  hm0 : 0 < m0n
  hτT : τ ≤ T
  hTn : ((n₀ : ℝ) + 2) ^ 3 * T ≤ (n₀ + 1) ^ 3
  herr : (m1n / md : ℝ) / (α * (m0n / md) ^ 2) * ((XM (2 * H) τ / (1 - τ) + (2 * H + XM (2 * H) τ)) ^ 2 *
    (((n₀ : ℝ) + 1) ^ 3 * T ^ (n₀ + 1))) ≤ err
  hρ : 0 < ρ
  hρ1 : τ ^ (n₀ + 1) * (2 * H + XM (2 * H) τ) < (m0n / md) / (2 * τ) * ρ ^ 2
  hρ2 : 2 * (2 * H / (1 - τ) ^ 2 * ρ) < σ
  hov : 1 ≤ 2 * (H : ℝ) * (α / (1 - α))
  -- the interval of the tips
  hl : α ≤ l - ρ
  hr : r' + ρ ≤ τ
  hrr : r + XM (2 * H) τ / (1 - τ) * τ ^ (n₀ + 1) / (m0n / md) ≤ r'
  hσ1 : σ ≤ 1
  hδ : σ ≤ δ
  hδ1 : 1 + δ < (2 * H + 1) * l
  hδ2 : 2 + δ + 2 * H / (1 - τ) ^ 2 * (r' - l) ≤ (2 * H + 1) * l
  hδ3 : 2 + δ < XM (2 * H) l
  hN : σ < l ^ N * (XM (2 * H) l - 1)
  hDN : fc + mc ≤ N
  hθ : 1 + σ / l ^ (fc + mc) ≤ θ
  hθ1 : 1 + δ + 2 * H / (1 - τ) ^ 2 * (r' - l) ≤ θ
  hsmall : J * δ + r' ^ J * (XM (2 * H) τ / (1 - τ)) < 1
  herr0 : err < par.D0 / Nc.U
  hLe : err < par.Lmin / Nc.U
  hν : 0 < ν₁ ∧ ν₁ < 1 ∧ 0 < ν₂
  hν1 : (par.mlo / Nc.U : ℝ) * (m1n / md) * (par.Lmin / Nc.U) ≤ (m0n / md) * (1 - ν₁) * (par.Lmin / Nc.U - err)
  hν2 : (m1n / md : ℝ) * (1 + ν₂) ≤ (m0n / md) * (par.mhi / Nc.U)
  hΦ : (1 + ν₂) * (par.Lmax / Nc.U) * r' ^ lev ≤ Φ * (m0n / md)
  hΦ1 : Φ * (m1n / md) * η ≤ ν₂ * (par.Lmin / Nc.U - err)
  hΦ0 : 0 < Φ
  hκ : ((n₀ : ℝ) + 1) ^ 3 * T ^ (n₀ + 1) * (par.Lmax / Nc.U / (m0n / md)) / l ≤ κ
  hη : 1 ≤ η * (1 - κ)
  hη0 : 0 ≤ η
  ct1 : (Nc.t1 : ℝ) ≤ l * Nc.U
  ct2 : r' * Nc.U ≤ Nc.t2
  cθ : Nc.U * θ ≤ Nc.Θ
  cε : Nc.U * err ≤ Nc.e
  -- the start
  hlr : l ≤ r
  st1 : (Ns.t1 : ℝ) ≤ l * Ns.U
  st2 : l * Ns.U ≤ Ns.t2
  hA1 : (A1 : ℝ) ≤ Ns.U * (1 + H * l / (1 - l) - ε₂)
  hA2 : Ns.U * (1 + H * l / (1 - l) + ε₂) ≤ A2
  hB1 : (B1 : ℝ) ≤ Ns.U * (H * l / (1 - l) ^ 2 - ε₁)
  hB2 : Ns.U * (H * l / (1 - l) ^ 2 + ε₁) ≤ B2
  ha1 : (a1 : ℝ) ≤ Ns.U * (1 + H * l / (1 - l))
  ha2 : Ns.U * (1 + H * l / (1 - l)) ≤ a2
  hb1 : (b1 : ℝ) ≤ Ns.U * (H * l / (1 - l) ^ 2)
  hb2 : Ns.U * (H * l / (1 - l) ^ 2) ≤ b2
  hXa : (Xa : ℝ) ≤ w1n - Ns.U * err
  hYb : y2n + Ns.U * err ≤ Yb
  hXc : (Xc : ℝ) ≤ Nc.U * (w1n / Ns.U - err - 2 * H / (1 - τ) ^ 2 * (r' - l))
  hXd : Nc.U * (w2n / Ns.U + 2 * H / (1 - τ) ^ 2 * (r' - l)) ≤ Xd
  hε₁ : 2 * H / (1 - τ) ^ 3 * (r - l) ≤ ε₁
  hε₂ : ε₁ / α * (r - l) ≤ ε₂
  i1 : (y2n / Ns.U + n₀ * (w2n / Ns.U)) * ρ / α < w1n / Ns.U
  i2 : (w2n / Ns.U : ℝ) < XM (2 * H) l
  i3 : l ^ n₀ * (XM (2 * H) l + (y2n / Ns.U + n₀ * (w2n / Ns.U) + n₀ * XM (2 * H) l + XM (2 * H) l / (1 - l))
    * ρ / α) < (m0n / md) / (2 * τ) * ρ ^ 2
  i4 : (m1n / md : ℝ) / (α * (m0n / md) ^ 2) *
    (n₀ * (XM (2 * H) τ / (1 - τ) + y2n / Ns.U + n₀ * (w2n / Ns.U)) ^ 2 * l ^ n₀) ≤ err
  i5 : l ^ n₀ * ((MU / Ns.U - y1n / Ns.U) / (m0n / md)) + Φ * r' ^ n₀ ≤ r - l
  i6 : w2n / Ns.U + 2 * H / (1 - τ) ^ 2 * (r' - l) ≤ (2 * H + 1) * l
  -- no double zeros below `l`
  hps₀ : ps = ps₀ ++ ps₁
  bv : Nb.valid = true
  bB : Nb.B = 2 * H
  bk : Nb.kOk H Zb m0b m1b mdb ps₀ = true
  bt1 : (Nb.t1 : ℝ) ≤ (l - ζ) * Nb.U
  bt2 : l * Nb.U ≤ Nb.t2
  brun : Ns.run Fr ps₀ c1 c2 d1 d2 = true
  blow : Ns.runP (Ns.low Fb gb Cb ps₁) ps₀ a1 a2 b1 b2 = true
  hζ : 0 ≤ ζ
  hlζ : 0 < l - ζ
  hc1 : (c1 : ℝ) ≤ Ns.U * (1 + H * l / (1 - l) - e₂)
  hc2 : Ns.U * (1 + H * l / (1 - l) + e₂) ≤ c2
  hd1 : (d1 : ℝ) ≤ Ns.U * (H * l / (1 - l) ^ 2 - e₁)
  hd2 : Ns.U * (H * l / (1 - l) ^ 2 + e₁) ≤ d2
  he₁ : 2 * H / (1 - τ) ^ 3 * ζ ≤ e₁
  he₂ : e₁ / (l - ζ) * ζ ≤ e₂
  hnζ : n₀ * (ζ / (l - ζ)) ≤ 1 / 2
  hgb : Ns.U * (ζ / (l - ζ) * (2 * (Cb / Ns.U))) ≤ gb
  hm0b : 0 < m0b
  hmρ : 2 * (Cb / Ns.U) * l ^ n₀ ≤ m0b / mdb * (l - α)
  tB : Nt.B = 2 * H
  tU : 0 < Nt.U
  tcov : Nt.cover Ft H s₀ tiles = true
  tne : tiles ≠ []
  ts : (H * (s₀ * s₀) : ℕ) ≤ (Nt.U - s₀) * (Nt.U - s₀)
  ts' : s₀ < Nt.U
  tend : (l - ζ) * Nt.U ≤ ((tiles.getLast?.getD 0 : ℕ) : ℝ)

end

end Pronic.Gaps
