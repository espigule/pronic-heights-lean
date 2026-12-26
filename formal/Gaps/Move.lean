import Gaps.Tip

/-!
# From one tip to the next one

`Tip.move`: if the digits of a tip contain a usable pattern, then the least double zero of the series in which
the pattern digit is lowered by one is a new tip. It is larger than the old one, and there is a gap to its left.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

namespace Data

open Pronic.Gaps.Frame

/-- A tip: `v` is the least double zero of the series that agree with `a` up to the degree `n`, and every
double zero in `[L, R]` belongs to such a series. -/
structure Tip (F : Data H) (a : ℕ → ℤ) (n : ℕ) (v L R : ℝ) : Prop where
  dz : F.Dz a v
  hn : F.n₀ ≤ n
  lv : F.l ≤ v
  Lα : F.α ≤ L
  Lv : L < v
  Rr : R ≤ F.r
  rad : v + F.Φ * v ^ n ≤ R
  min : ∀ b x, F.Dz b x → (∀ j ≤ n, b j = a j) → v ≤ x
  free : ∀ b x, Bdd H b → b 0 = 1 → rval b x = 0 → rder b x = 0 → L ≤ x → x ≤ R → ∀ j ≤ n, b j = a j
  tail : ∀ k, n < k → W (dig H a k) v ≤ 1 + F.δ

variable {F : Data H} {a b : ℕ → ℤ} {n s : ℕ} {v x L R : ℝ}

theorem Tip.vR (T : F.Tip a n v L R) : v < R := by
  have h1 := T.rad
  have h2 := mul_pos F.hΦ0 (pow_pos (pos T.dz.mem) n)
  linarith

theorem r_le (F : Data H) : F.r ≤ F.r' := by
  have h1 := F.hrr
  have hτ := F.τ_pos
  have hτ1 := F.hτ
  have hm := F.hm
  have : 0 ≤ XM (2 * H) F.τ / (1 - F.τ) * F.τ ^ (F.n₀ + 1) / F.m₀ := by
    have h2 : 0 ≤ XM (2 * H) F.τ := by
      unfold XM; push_cast
      exact div_nonneg (by positivity) (by linarith)
    have h3 : 0 < 1 - F.τ := by linarith
    positivity
  linarith

theorem Tip.mem (T : F.Tip a n v L R) : v ∈ Icc F.l F.r' :=
  ⟨T.lv, (T.vR.le.trans T.Rr).trans F.r_le⟩

theorem Tip.tl (T : F.Tip a n v L R) : Tl F.θ v (dig H a n) := fun k hk => by
  rw [S_dig]
  have h1 := T.tail (n + k) (by omega)
  have h2 := F.hθ1
  have h3 : 0 ≤ 2 * (H : ℝ) / (1 - F.τ) ^ 2 * (F.r' - F.l) :=
    mul_nonneg (by positivity) (by linarith [T.mem.1, T.mem.2])
  linarith

/-- A double zero in the free interval of a tip is one of a series with the prefix of the frame. -/
theorem Tip.dz_of (T : F.Tip a n v L R) (hb : Bdd H b) (h0 : b 0 = 1) (h1 : rval b x = 0)
    (h2 : rder b x = 0) (hL : L ≤ x) (hR : x ≤ R) : F.Dz b x := by
  have h3 := T.free b x hb h0 h1 h2 hL hR
  refine ⟨hb, fun j hj => (h3 j (hj.trans T.hn)).trans (T.dz.pre j hj), ⟨T.Lα.trans hL, ?_⟩, h1, h2⟩
  have h4 := F.hr
  have h5 := F.hρ
  linarith [T.Rr, F.r_le]

theorem M_small {g : ℕ → ℤ} (hg : Dig (2 * H) g) (hv : v ∈ Icc F.l F.r') (hW : W g v ≤ F.δ) :
    M g v < 1 := by
  obtain ⟨J, hJ⟩ := F.hsmall
  have hv3 := (mem_big hv).2.2
  have h0 := pos hv3
  have h1 := lt_one hv3
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  have h2 := M_le_step h0 h1 J hg
  have h3 := XM_nonneg hg h0 h1
  have h4 := XM_mono hB hv3.2 F.hτ
  have hτ1 := F.hτ
  have h5 : v ^ J * (XM (2 * H) v / (1 - v)) ≤ F.r' ^ J * (XM (2 * H) F.τ / (1 - F.τ)) :=
    mul_le_mul (pow_le_pow_left₀ h0.le hv.2 J) (div_le_div₀ (h3.trans h4) h4 (by linarith) (by linarith [hv3.2]))
      (div_nonneg h3 (by linarith)) (pow_nonneg (h0.le.trans hv.2) J)
  have h6 : (J : ℝ) * W g v ≤ J * F.δ := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg J)
  linarith

/-- The arithmetic of the separation: the distance `z` of a double zero lies in the interval around the
distance `y` of the new tip only if its moment lies in the interval of the field `sep`. -/
theorem sep_arith {κ κ' Λ e y z p : ℝ} (hp : 0 < p) (hm : 0 < F.m₀) (hm1 : 0 < F.m₁) (hκ0 : F.m₀ ≤ κ)
    (hκ0' : F.m₀ ≤ κ') (hκ1 : κ ≤ F.m₁) (hκ1' : κ' ≤ F.m₁) (hΛ : F.Lmin ≤ Λ) (he0 : 0 ≤ e)
    (he1 : e ≤ F.err) (hy0 : 0 < y) (hz1 : (1 - F.ν₁) * y ≤ z) (hz2 : z ≤ (1 + F.ν₂) * y)
    (h : p * (Λ - e) = κ * y) :
    (1 - F.μ₁) * (p * Λ) ≤ κ' * z ∧ κ' * z ≤ (1 + F.μ₂) * (p * Λ) := by
  obtain ⟨hν0, hν1, hν2⟩ := F.hν
  have hΛ0 : 0 < Λ := F.hL.trans_le hΛ
  have hκ' : 0 < κ' := hm.trans_le hκ0'
  have hz0 : 0 < z := (mul_pos (by linarith) hy0).trans_le hz1
  constructor
  · have h2 : F.m₀ * ((1 - F.ν₁) * y) ≤ κ' * z :=
      mul_le_mul hκ0' hz1 (mul_nonneg (by linarith) hy0.le) hκ'.le
    have h3 : p * (Λ - e) ≤ F.m₁ * y := by
      rw [h]; exact mul_le_mul_of_nonneg_right hκ1 hy0.le
    have h4 : (1 - F.μ₁) * F.m₁ * Λ ≤ F.m₀ * (1 - F.ν₁) * (Λ - F.err) := by
      have h5 := F.hν1
      have h6 : (1 - F.μ₁) * F.m₁ ≤ F.m₀ * (1 - F.ν₁) := by
        by_contra hcon
        rw [not_le] at hcon
        have h7 : 0 ≤ F.m₀ * (1 - F.ν₁) := mul_nonneg hm.le (by linarith)
        have h8 := mul_lt_mul_of_pos_right hcon F.hL
        have h9 : 0 ≤ F.m₀ * (1 - F.ν₁) * F.err := mul_nonneg h7 (he0.trans he1)
        linarith
      have h7 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 hΛ)
      linarith
    have h5 : (1 - F.μ₁) * F.m₁ * (p * Λ) ≤ F.m₁ * (F.m₀ * ((1 - F.ν₁) * y)) := by
      have h6 := mul_le_mul_of_nonneg_left h4 hp.le
      have h7 : F.m₀ * (1 - F.ν₁) * (p * (Λ - F.err)) ≤ F.m₀ * (1 - F.ν₁) * (F.m₁ * y) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) (mul_nonneg hm.le (by linarith))
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
      linarith
    have h6 : F.m₁ * ((1 - F.μ₁) * (p * Λ)) ≤ F.m₁ * (κ' * z) := by
      linarith [mul_le_mul_of_nonneg_left h2 hm1.le]
    exact le_of_mul_le_mul_left h6 hm1
  · have h2 : κ' * z ≤ F.m₁ * ((1 + F.ν₂) * y) := mul_le_mul hκ1' hz2 hz0.le hm1.le
    have h3 : F.m₀ * y ≤ p * Λ := by
      have h4 : F.m₀ * y ≤ κ * y := mul_le_mul_of_nonneg_right hκ0 hy0.le
      have h5 : p * (Λ - e) ≤ p * Λ := mul_le_mul_of_nonneg_left (by linarith) hp.le
      linarith
    have h4 := F.hν2
    have h6 : 0 ≤ 1 + F.μ₂ := by
      by_contra h7
      have h8 := mul_pos hm1 (by linarith : (0 : ℝ) < 1 + F.ν₂)
      have h9 := mul_neg_of_pos_of_neg hm (not_le.1 h7)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 h6
    have h7 := mul_le_mul_of_nonneg_right h4 hy0.le
    linarith

set_option maxHeartbeats 1000000 in
/-- **The move.** A usable pattern in the digits of a tip gives a tip further right, with a gap to its left. -/
theorem Tip.move (T : F.Tip a n v L R) (hP : F.Pat (dig H a n) s) (hs : F.lev ≤ s) :
    ∃ a' v' L' R' ω, F.Tip a' (n + s) v' L' R' ∧ v < v' ∧ v' - v ≤ v ^ (n + s) * (F.Lmax / F.m₀) ∧
      Tl F.θ v (dig H a' (n + s)) ∧ 0 ≤ ω ∧ ω ≤ F.err ∧
      W (dig H a' (n + s)) v = 1 + W (S (dig H a n) s) v - ω := by
  obtain ⟨hs1, hs2⟩ := F.pat_pos _ _ hP
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  have hv := T.mem
  obtain ⟨hv1, hv2, hv3⟩ := mem_big hv
  have h0 := pos hv3
  have h1 := lt_one hv3
  have hτ1 := F.hτ
  have hm := F.hm
  have hm1 := m₁_pos hv3 T.dz.bdd T.dz.pre
  have hm01 : F.m₀ ≤ F.m₁ := by
    have := F.hK a T.dz.bdd T.dz.pre v hv3
    exact this.1.trans this.2
  have hδ0 : 0 < F.δ := F.hσ.1.trans_le F.hδ
  have hni : F.n₀ < n + s := by have := T.hn; omega
  set i := n + s with hi
  have hgi : S (dig H a n) s = dig H a i := S_dig a n s
  have hai : a i + 1 ≤ H := by
    simp only [dig] at hs2
    rw [show s - 1 + n + 1 = i by omega] at hs2
    omega
  have hWg := T.tail i (by omega)
  have hWg0 := W_nonneg (dig_dig T.dz.bdd i) h0
  have hXl : XM (2 * H) F.l ≤ XM (2 * H) v := XM_mono hB hv.1 h1
  -- a series with the raised coefficient
  obtain ⟨b₀, x₀, hb₀, e1, e2, -⟩ := realize T.dz hni hv1 hv2 (c := 1) (e := fun _ => 0) (L := 0)
    (by have := (abs_le.1 (T.dz.bdd i)).1; rw [abs_le]; constructor <;> omega) (fun _ => ⟨le_rfl, hB⟩)
    (fun _ _ => rfl) (by rw [W_zero]; push_cast; linarith [F.hσ.2])
    (by rw [W_zero, pow_zero, one_mul]; push_cast; linarith [F.hδ3])
  -- the least one
  obtain ⟨a', v', hz, e3, hmin⟩ := exists_min b₀ i ⟨b₀, x₀, hb₀, fun _ _ => rfl⟩
  have ea : ∀ j < i, a' j = a j := fun j hj => (e3 j hj.le).trans (e1 j hj)
  have ei : a' i = a i + 1 := (e3 i le_rfl).trans e2
  obtain ⟨ω, κ, hω0, hω1, hω2, hκ0, hκ1, hW, hM⟩ := position T.dz hz ea hni
  have hc1 : ((a' i - a i : ℤ) : ℝ) = 1 := by rw [ei]; push_cast; ring
  rw [hc1] at hW
  have hκ : 0 < κ := hm.trans_le hκ0
  have hpw := pow_pos h0 i
  have hiω : 0 ≤ (i : ℝ) * ω := by positivity
  have hdg := dig_dig T.dz.bdd i
  have hdg' := dig_dig hz.bdd i
  have herr0 : 0 ≤ F.err := hω0.trans hω1
  -- it lies to the right of `v`
  have hθg : ∀ k, W (S (dig H a i) k) v ≤ F.θ := fun k => by
    rw [S_dig]
    cases k with
    | zero => have := T.tl s hs1; rwa [S_dig] at this
    | succ k => have := T.tl (s + (k + 1)) (by omega); rwa [S_dig, ← Nat.add_assoc] at this
  have hcost := F.cost v hv (dig H a i) (dig H a' i) 1 (-ω) hdg hdg' (fun k _ => hθg k) le_rfl
    (by rw [abs_neg, abs_of_nonneg hω0]; exact hω1) (by rw [hW]; push_cast; ring)
  have hvv : v < v' := by
    have h2 : 0 < κ * (v' - v) / v ^ i := by linarith [F.herr0]
    have h3 : 0 < κ * (v' - v) := by
      by_contra h
      exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hpw.le) (not_le.2 h2)
    linarith [(pos_iff_pos_of_mul_pos h3).1 hκ]
  -- a first bound for the distance
  have hv' : v' ∈ Icc F.l F.r' := by
    refine ⟨hv.1.trans hvv.le, ?_⟩
    have h2 := M_le hdg' h0 h1
    have h3 := M_nonneg hdg h0
    have h4 := XM_mono hB hv3.2 hτ1
    have h5 := XM_nonneg hdg h0 h1
    have hY : XM (2 * H) v / (1 - v) ≤ XM (2 * H) F.τ / (1 - F.τ) :=
      div_le_div₀ (h5.trans h4) h4 (by linarith) (by linarith [hv3.2])
    have h6 : κ * (v' - v) ≤ XM (2 * H) F.τ / (1 - F.τ) * v ^ i := by
      rw [← div_le_iff₀ hpw]; linarith
    have h7 : F.m₀ * (v' - v) ≤ κ * (v' - v) := mul_le_mul_of_nonneg_right hκ0 (by linarith)
    have h8 : v ^ i ≤ F.τ ^ (F.n₀ + 1) :=
      (pow_le_pow_left₀ h0.le hv3.2 i).trans (pow_le_pow_of_le_one F.τ_pos.le hτ1.le hni)
    have h9 : 0 ≤ XM (2 * H) F.τ / (1 - F.τ) := div_nonneg (h5.trans h4) (by linarith)
    have h10 : v' - v ≤ XM (2 * H) F.τ / (1 - F.τ) * F.τ ^ (F.n₀ + 1) / F.m₀ := by
      rw [le_div_iff₀ hm]
      linarith [mul_le_mul_of_nonneg_left h8 h9]
    linarith [F.hrr, T.vR, T.Rr]
  have hv3' := (mem_big hv').2.2
  -- its tail
  have htail : ∀ k, i < k → W (dig H a' k) v' ≤ 1 + F.δ := by
    refine tail_of_min hz hni.le hv' (fun b x hb h => hmin b x hb fun j hj => (h j hj).trans (e3 j hj)) ?_
    have h2 := W_transfer hdg' hv hv'
    have h3 := F.hδ2
    have h4 : (2 * (H : ℝ) + 1) * F.l ≤ (2 * H + 1) * v' := mul_le_mul_of_nonneg_left hv'.1 (by positivity)
    linarith
  have htl : Tl F.θ v (dig H a' i) := fun k hk => by
    rw [S_dig]
    have h2 := W_transfer (dig_dig hz.bdd (i + k)) hv' hv
    linarith [htail (i + k) (by omega), F.hθ1]
  -- its distance
  obtain ⟨hL1, hL2, hsep⟩ := F.sep v hv (dig H a n) (dig H a' i) s ω (dig_dig T.dz.bdd n) hdg' T.tl htl
    hP hs hω0 hω1 (by rw [hgi]; exact hW)
  rw [hgi] at hL1 hL2 hsep
  set Λ := M (dig H a' i) v - M (dig H a i) v with hΛ
  have hdκ : κ * (v' - v) = (Λ - i * ω) * v ^ i := by
    rw [hM]; field_simp; ring
  have hd0 : 0 < v' - v := by linarith
  have hup : v' - v ≤ v ^ i * (F.Lmax / F.m₀) := by
    have h2 : F.m₀ * (v' - v) ≤ κ * (v' - v) := mul_le_mul_of_nonneg_right hκ0 hd0.le
    have h3 : (Λ - i * ω) * v ^ i ≤ F.Lmax * v ^ i := mul_le_mul_of_nonneg_right (by linarith) hpw.le
    rw [← mul_div_assoc, le_div_iff₀ hm]
    linarith
  have hlow : (F.Lmin - F.err) * v ^ i ≤ F.m₁ * (v' - v) := by
    have h2 : κ * (v' - v) ≤ F.m₁ * (v' - v) := mul_le_mul_of_nonneg_right hκ1 hd0.le
    have h3 : (F.Lmin - F.err) * v ^ i ≤ (Λ - i * ω) * v ^ i :=
      mul_le_mul_of_nonneg_right (by linarith) hpw.le
    linarith
  obtain ⟨hν0, hν1, hν2⟩ := F.hν
  -- the new free interval is contained in the old one
  have hRR : v + (1 + F.ν₂) * (v' - v) ≤ R := by
    refine le_trans ?_ T.rad
    have h2 : (1 + F.ν₂) * (v' - v) ≤ (1 + F.ν₂) * (v ^ i * (F.Lmax / F.m₀)) :=
      mul_le_mul_of_nonneg_left hup (by linarith)
    have h3 : v ^ s ≤ F.r' ^ F.lev :=
      (pow_le_pow_of_le_one h0.le h1.le hs).trans (pow_le_pow_left₀ h0.le hv.2 _)
    have h4 : (1 + F.ν₂) * F.Lmax * v ^ s ≤ F.Φ * F.m₀ := by
      refine (mul_le_mul_of_nonneg_left h3 ?_).trans F.hΦ
      have : 0 ≤ F.Lmax := F.hL.le.trans (hL1.trans hL2)
      positivity
    have h5 : (1 + F.ν₂) * (v ^ i * (F.Lmax / F.m₀)) = v ^ n * ((1 + F.ν₂) * F.Lmax * v ^ s / F.m₀) := by
      rw [hi, pow_add]; ring
    have h6 : (1 + F.ν₂) * F.Lmax * v ^ s / F.m₀ ≤ F.Φ := by rwa [div_le_iff₀ hm]
    rw [h5] at h2
    have h7 := mul_le_mul_of_nonneg_left h6 (pow_nonneg h0.le n)
    linarith
  refine ⟨a', v', v + (1 - F.ν₁) * (v' - v), v + (1 + F.ν₂) * (v' - v), ω, ⟨hz, hni.le, hv'.1, ?_, ?_, hRR.trans T.Rr,
    ?_, fun b x hb h => hmin b x hb fun j hj => (h j hj).trans (e3 j hj), ?_, htail⟩, hvv, hup, htl, hω0, hω1,
    by rw [hgi]; exact hW⟩
  · nlinarith [hv3.1]
  · nlinarith
  · -- the radius
    have h2 := F.hη i hni v v' hv.1 hv.2 hvv.le hup
    have h3 : F.Φ * v' ^ i ≤ F.Φ * (F.η * v ^ i) := mul_le_mul_of_nonneg_left h2 F.hΦ0.le
    have h4 : F.Φ * F.m₁ * F.η * v ^ i ≤ F.ν₂ * (F.Lmin - F.err) * v ^ i :=
      mul_le_mul_of_nonneg_right F.hΦ1 hpw.le
    have h5 : F.ν₂ * ((F.Lmin - F.err) * v ^ i) ≤ F.ν₂ * (F.m₁ * (v' - v)) :=
      mul_le_mul_of_nonneg_left hlow hν2.le
    have h6 : F.m₁ * (F.Φ * (F.η * v ^ i)) ≤ F.m₁ * (F.ν₂ * (v' - v)) := by linarith
    have h7 := le_of_mul_le_mul_left h6 hm1
    linarith
  · -- every double zero in the new interval begins with the new prefix
    intro b x hb hb0 hb1 hb2 hx1 hx2
    have hxv : v < x := by nlinarith
    have hxL : L ≤ x := T.Lv.le.trans hxv.le
    have hxR : x ≤ R := hx2.trans hRR
    have hag := T.free b x hb hb0 hb1 hb2 hxL hxR
    have hbz := T.dz_of hb hb0 hb1 hb2 hxL hxR
    -- the first difference
    have hex : ∃ j, b j ≠ a j := by
      by_contra h
      simp only [not_exists, not_not] at h
      have h2 : b = a := funext h
      rw [h2] at hbz
      exact absurd (T.dz.unique hbz) hxv.ne
    classical
    set j := Nat.find hex with hj
    have hj1 : b j ≠ a j := Nat.find_spec hex
    have hj2 : ∀ k < j, b k = a k := fun k hk => by
      by_contra h
      exact Nat.find_min hex hk h
    have hnj : n < j := by
      by_contra h
      exact hj1 (hag j (not_lt.1 h))
    obtain ⟨k, hk1, hk⟩ : ∃ k, 1 ≤ k ∧ j = n + k := ⟨j - n, by omega, by omega⟩
    obtain ⟨ω', κ', hω0', hω1', hω2', hκ0', hκ1', hW', hM'⟩ := position T.dz hbz hj2 (by have := T.hn; omega)
    have hgj : S (dig H a n) k = dig H a j := by rw [S_dig, hk]
    have hdb := dig_dig hbz.bdd j
    have hda := dig_dig T.dz.bdd j
    have hpj := pow_pos h0 j
    have hκ' : 0 < κ' := hm.trans_le hκ0'
    have hjω : 0 ≤ (j : ℝ) * ω' := by positivity
    have hWa := T.tail j hnj
    rcases lt_or_gt_of_ne hj1 with h | h
    · -- a lowered coefficient gives a double zero to the left of `v`
      exfalso
      have h2 := W_nonneg hdb h0
      have h3 : ((b j - a j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : b j - a j ≤ -1)
      have h4 : W (dig H b j) v ≤ F.δ := by linarith
      have h5 := M_small hdb hv h4
      have h6 := W_le_M hda h0 h1
      have h7 : 0 < κ' * (x - v) / v ^ j := div_pos (mul_pos hκ' (by linarith)) hpj
      linarith
    · -- a raised coefficient at the pattern, or a contradiction to the separation
      by_cases hks : k = s ∧ b j - a j = 1
      · obtain ⟨hks1, hks2⟩ := hks
        have hji : j = i := by rw [hk, hks1]
        intro m hm'
        rcases Nat.lt_or_eq_of_le hm' with h2 | h2
        · rw [ea m h2]; exact hj2 m (by omega)
        · rw [h2, ei, ← hji]; omega
      · exfalso
        have hck : b j - a j ≤ dig H a n (k - 1) := by
          simp only [dig]
          rw [show k - 1 + n + 1 = j by omega]
          have := (abs_le.1 (hb j)).2
          omega
        refine hsep k (b j - a j) (dig H b j) ω' (j * ω') hk1 (by omega) hck hks hdb hω0' hω1' hjω hω2'
          (by rw [hgj]; exact hW') ?_
        rw [hgj, hM']
        have e4 : v ^ k * (κ' * (x - v) / v ^ j + j * ω' - j * ω') = κ' * (x - v) / v ^ n := by
          rw [hk, pow_add]; field_simp; ring
        have hpn := pow_pos h0 n
        have hps := pow_pos h0 s
        have e5 : v ^ s * (Λ - i * ω) = κ * (v' - v) / v ^ n := by
          rw [eq_div_iff hpn.ne', hdκ, hi, pow_add]; ring
        rw [e4]
        set y := (v' - v) / v ^ n with hy
        set z := (x - v) / v ^ n with hz'
        have hy0 : 0 < y := div_pos hd0 hpn
        have hz1 : (1 - F.ν₁) * y ≤ z := by
          rw [hy, hz', ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hpn.le
        have hz2 : z ≤ (1 + F.ν₂) * y := by
          rw [hy, hz', ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hpn.le
        have hz0 : 0 < z := (mul_pos (by linarith) hy0).trans_le hz1
        have e6 : κ' * (x - v) / v ^ n = κ' * z := by rw [hz', mul_div_assoc]
        have e7 : v ^ s * (Λ - i * ω) = κ * y := by rw [e5, hy, mul_div_assoc]
        rw [e6]
        exact sep_arith hps hm hm1 hκ0 hκ0' hκ1 hκ1' hL1 hiω hω2 hy0 hz1 hz2 e7

end Data

end

end Pronic.Gaps
