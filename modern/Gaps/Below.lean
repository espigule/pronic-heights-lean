import Gaps.Run

/-!
# No double zeros below the point `l`

* Far from `l` the parameter interval is covered by small intervals; on each of them `Num.dead` excludes the
  weight and the moment that the digits of a double zero must have (`Num.cover`).
* If the double zero `x ≤ l` of `b` is close to `l`, then `b` begins with the first digits `ps₀`. Seen from `l`,
  the digits of `b` after degree `k` have at most the moment that remains after the first `k` digits. Digit by
  digit this forces `b` to have all digits of the first tip (`Num.low`), and then the double zero is extremely
  close to `l` (`below_state`).
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

namespace Num

variable (N : Num)

/-- The digits `ps` are forced for a double zero slightly below `l`. `g` bounds the error of the weights and
`C` the moments. -/
def low (F g C : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, Y2 => Nat.ble Y2 C
  | p :: ps, X1, X2, Y1, Y2 => Nat.ble Y2 C && Nat.ble (p * N.U) (N.b1 * X1 / N.U) && Nat.ble X2 Y1 &&
      allB (N.B + 1) (fun d => Nat.beq d p || (Nat.blt (N.b2 * X2 / N.U + 1) (d * N.U) ||
        N.dead F (N.b1 * (X1 - g) / N.U - d * N.U) (N.b2 * X2 / N.U + 1 - d * N.U)
          (N.b1 * (0 - X2) / N.U) (N.b2 * (Y2 - (X1 - g)) / N.U + 1))) &&
      low F g C ps (N.b1 * X1 / N.U - p * N.U) (N.b2 * X2 / N.U + 1 - p * N.U)
        (N.b1 * (Y1 - X2) / N.U) (N.b2 * (Y2 - X1) / N.U + 1)

/-- The same data on another interval of parameters. -/
def on (s1 s2 : ℕ) : Num :=
  { N with t1 := s1, t2 := s2, b1 := N.U * N.U / s2, b2 := N.U * N.U / s1 + 1 }

/-- There is no double zero in `[s1, s2] / U`. -/
def tile (F H s1 s2 : ℕ) : Bool := (N.on s1 s2).valid &&
  (N.on s1 s2).dead F (N.U + H * s1 * N.U / (N.U - s1)) (N.U + (H * s2 * N.U / (N.U - s2) + 1))
    (H * s1 * N.U * N.U / ((N.U - s1) * (N.U - s1))) (H * s2 * N.U * N.U / ((N.U - s2) * (N.U - s2)) + 1)

/-- There is no double zero between the first and the last of the given numbers. -/
def cover (F H : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | s, s' :: rest => N.tile F H s s' && cover F H s' rest

end Num

noncomputable section

variable {H : ℕ} {b : ℕ → ℤ}

/-! ### Far from `l` -/

namespace Num

variable {N : Num}

set_option maxHeartbeats 400000 in
/-- **Soundness of `tile`.** -/
theorem tile_sound {F s1 s2 : ℕ} (hB : N.B = 2 * H) (hc : N.tile F H s1 s2 = true) {t : ℝ}
    (h1 : (s1 : ℝ) ≤ t * N.U) (h2 : t * N.U ≤ s2) (hb : Bdd H b) (hb0 : b 0 = 1) (hz : rval b t = 0)
    (hd : rder b t = 0) : False := by
  rw [tile, Bool.and_eq_true] at hc
  obtain ⟨hv, hdead⟩ := hc
  have hok : (N.on s1 s2).Ok 0 0 t := ok_of_valid hv h1 h2 (by simp) (by simp)
  have hU : (0 : ℝ) < N.U := by exact_mod_cast hok.U0
  have h0 := hok.t0
  have h1t := hok.tl
  simp only [valid, Bool.and_eq_true, Nat.blt_eq] at hv
  have hs2 : s2 < N.U := hv.1.1.1.1.1.1.2
  obtain ⟨e1, e2⟩ := weight_zero hb hb0 h0 h1t
  rw [hz, sub_zero] at e1
  rw [hd, sub_zero] at e2
  have hs12 : (s1 : ℝ) ≤ s2 := h1.trans h2
  have hs12' : s1 ≤ s2 := by exact_mod_cast hs12
  have hs1' : s1 < N.U := lt_of_le_of_lt hs12' hs2
  have hs1 : s1 ≤ N.U := hs1'.le
  have hd1 : (0 : ℝ) < N.U - s1 := by
    have : (s1 : ℝ) < N.U := by exact_mod_cast hs1'
    linarith
  have hd2 : (0 : ℝ) < N.U - s2 := by
    have : (s2 : ℝ) < N.U := by exact_mod_cast hs2
    linarith
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have g1 : (N.U : ℝ) * (1 - t) ≤ N.U - s1 := by linarith
  have g2 : (N.U : ℝ) - s2 ≤ N.U * (1 - t) := by linarith
  have h1t' : 0 < 1 - t := by linarith
  have hq : 0 < (N.U : ℝ) * (1 - t) := mul_pos hU h1t'
  refine hok.not_dead F (g := dig H b 0) (by change Dig N.B _; rw [hB]; push_cast; exact dig_dig hb 0) hdead
    ⟨?_, ?_, ?_, ?_⟩
  · -- weight, lower bound
    change ((N.U + H * s1 * N.U / (N.U - s1) : ℕ) : ℝ) ≤ N.U * _
    rw [e1, Nat.cast_add]
    have h3 : ((H * s1 * N.U / (N.U - s1) : ℕ) : ℝ) ≤ N.U * (H * t / (1 - t)) := by
      refine div_le' (by omega) ?_
      rw [Nat.cast_sub hs1]; push_cast
      rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ h1t']
      have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hH hU.le)
      have h5 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ (H : ℝ) * s1)
      have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hH hd1.le)
      nlinarith
    linarith
  · -- weight, upper bound
    change N.U * _ ≤ ((N.U + (H * s2 * N.U / (N.U - s2) + 1) : ℕ) : ℝ)
    rw [e1, Nat.cast_add]
    have h3 : N.U * (H * t / (1 - t)) ≤ ((H * s2 * N.U / (N.U - s2) + 1 : ℕ) : ℝ) := by
      refine le_div' (by omega) ?_
      rw [Nat.cast_sub hs2.le]; push_cast
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ h1t']
      have h5 := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ (H : ℝ) * (t * N.U))
      have h6 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hH hq.le)
      nlinarith
    linarith
  · -- moment, lower bound
    change ((H * s1 * N.U * N.U / ((N.U - s1) * (N.U - s1)) : ℕ) : ℝ) ≤ N.U * _
    rw [e2]
    refine div_le' (Nat.mul_pos (by omega) (by omega)) ?_
    push_cast [Nat.cast_sub hs1]
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h5 : (N.U * (1 - t)) * (N.U * (1 - t)) ≤ ((N.U : ℝ) - s1) * (N.U - s1) :=
      mul_le_mul g1 g1 hq.le hd1.le
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (H : ℝ) * s1)
    have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (H : ℝ) * (((N.U : ℝ) - s1) * (N.U - s1)))
    nlinarith
  · -- moment, upper bound
    change N.U * _ ≤ ((H * s2 * N.U * N.U / ((N.U - s2) * (N.U - s2)) + 1 : ℕ) : ℝ)
    rw [e2]
    refine le_div' (Nat.mul_pos (by omega) (by omega)) ?_
    push_cast [Nat.cast_sub hs2.le]
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h5 : ((N.U : ℝ) - s2) * (N.U - s2) ≤ (N.U * (1 - t)) * (N.U * (1 - t)) :=
      mul_le_mul g2 g2 hd2.le hq.le
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (H : ℝ) * (t * N.U))
    have h7 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ (H : ℝ) * ((N.U * (1 - t)) * (N.U * (1 - t))))
    nlinarith

/-- **Soundness of `cover`.** -/
theorem cover_sound {F : ℕ} (hB : N.B = 2 * H) {rest : List ℕ} : ∀ {s : ℕ}, N.cover F H s rest = true →
    ∀ {t : ℝ}, (s : ℝ) ≤ t * N.U → t * N.U ≤ ((rest.getLast?.getD 0 : ℕ) : ℝ) → rest ≠ [] →
    Bdd H b → b 0 = 1 → rval b t = 0 → rder b t = 0 → False := by
  induction rest with
  | nil => intro s _ t _ _ h; exact absurd rfl h
  | cons s' rest ih =>
    intro s hc t h1 h2 _ hb hb0 hz hd
    rw [cover, Bool.and_eq_true] at hc
    rcases le_total (t * N.U) s' with h | h
    · exact tile_sound hB hc.1 h1 h hb hb0 hz hd
    · cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.getD_some] at h2
        exact tile_sound hB hc.1 h1 h2 hb hb0 hz hd
      | cons s'' rest =>
        rw [List.getLast?_cons_cons] at h2
        exact ih hc.2 h h2 (by simp) hb hb0 hz hd

/-! ### Close to `l` -/

/-- **Soundness of `low`.** -/
theorem Ok.low_sound {θ ε l : ℝ} (h : N.Ok θ ε l) (hb : Bdd H b) (hB : N.B = 2 * H) {γ : ℝ} {F g C : ℕ}
    (hg : N.U * γ ≤ g) {n : ℕ} (hyp : ∀ k ≤ n, N.U * Mt H b l k ≤ C →
      Wt H b l k - γ ≤ W (dig H b k) l ∧ W (dig H b k) l ≤ Wt H b l k ∧ M (dig H b k) l ≤ Mt H b l k)
    {ps : List ℕ} : ∀ {k X1 X2 Y1 Y2 : ℕ}, k + ps.length = n → (X1 : ℝ) ≤ N.U * Wt H b l k →
      N.U * Wt H b l k ≤ X2 → (Y1 : ℝ) ≤ N.U * Mt H b l k → N.U * Mt H b l k ≤ Y2 →
      N.low F g C ps X1 X2 Y1 Y2 = true → Starts (dig H b k) ps ∧ N.U * Mt H b l n ≤ C := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  have hdg : ∀ k, Dig N.B (dig H b k) := fun k => by rw [hB]; push_cast; exact dig_dig hb k
  -- the enclosure of the true weight and moment
  have hin : ∀ {k X1 X2 Y2 : ℕ}, k ≤ n → (X1 : ℝ) ≤ N.U * Wt H b l k → N.U * Wt H b l k ≤ X2 →
      N.U * Mt H b l k ≤ Y2 → Y2 ≤ C → In N l (dig H b k) (X1 - g) X2 0 Y2 := by
    intro k X1 X2 Y2 hk h1 h2 h4 hC
    obtain ⟨p1, p2, p3⟩ := hyp k hk (h4.trans (by exact_mod_cast hC))
    have hW0 := W_nonneg (hdg k) h.t0
    refine ⟨sub_le' (mul_nonneg hU.le hW0) ?_, (mul_le_mul_of_nonneg_left p2 hU.le).trans h2,
      by simpa using mul_nonneg hU.le (M_nonneg (hdg k) h.t0), (mul_le_mul_of_nonneg_left p3 hU.le).trans h4⟩
    have := mul_le_mul_of_nonneg_left p1 hU.le
    linarith
  induction ps with
  | nil =>
    intro k X1 X2 Y1 Y2 hk h1 h2 h3 h4 hr
    rw [low, Nat.ble_eq] at hr
    have hk' : k = n := by simpa using hk
    rw [← hk']
    exact ⟨trivial, h4.trans (by exact_mod_cast hr)⟩
  | cons p ps ih =>
    intro k X1 X2 Y1 Y2 hk h1 h2 h3 h4 hr
    simp only [low, Bool.and_eq_true, Nat.ble_eq] at hr
    obtain ⟨⟨⟨⟨hC, h5⟩, h6⟩, h7⟩, h8⟩ := hr
    simp only [List.length_cons] at hk
    have hi := hin (by omega) h1 h2 h4 hC
    obtain ⟨d, hdB, hgd⟩ := dig_toNat (hdg k) 0
    obtain ⟨h9, h10⟩ := h.step (hdg k) hi hgd
    have h11 := allB_iff.1 h7 d hdB
    rw [Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h11
    rcases h11 with h11 | h11 | h11
    swap
    · exact absurd h11 h9
    swap
    · exact absurd h10 (h.not_dead F ((hdg k).shift 1) h11)
    -- the digit is the given one
    subst h11
    have hW := Wt_succ hb h.t0 h.tl k
    have hM := Mt_succ hb h.t0 h.tl k
    have hd : ((dig H b k 0 : ℤ) : ℝ) = d := by rw [hgd]; simp
    rw [hd] at hW
    have e1 : N.U * Wt H b l k = l * (N.U * d + N.U * Wt H b l (k + 1)) := by rw [hW]; ring
    have e2 : N.U * Mt H b l k - N.U * Wt H b l k = l * (N.U * Mt H b l (k + 1)) := by rw [hM]; ring
    have a1 : ((N.b1 * X1 / N.U : ℕ) : ℝ) ≤ N.U * d + N.U * Wt H b l (k + 1) :=
      h.mul_b1 (by rw [← e1]; exact h1)
    have h5' : ((d * N.U : ℕ) : ℝ) ≤ ((N.b1 * X1 / N.U : ℕ) : ℝ) := by exact_mod_cast h5
    have hW0 : 0 ≤ N.U * Wt H b l (k + 1) := by push_cast at h5' a1; linarith
    have a2 : N.U * d + N.U * Wt H b l (k + 1) ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) :=
      h.mul_b2 (by positivity) (by rw [← e1]; exact h2)
    have h6' : (X2 : ℝ) ≤ Y1 := by exact_mod_cast h6
    have hM0 : 0 ≤ N.U * Mt H b l (k + 1) := by
      have h8 : 0 ≤ l * (N.U * Mt H b l (k + 1)) := by rw [← e2]; linarith
      exact nonneg_of_mul_nonneg_right h8 h.t0
    have hle : d * N.U ≤ N.b2 * X2 / N.U + 1 := not_lt.1 h9
    have hXY : X1 ≤ Y2 := by
      have : (X1 : ℝ) ≤ Y2 := by linarith
      exact_mod_cast this
    obtain ⟨r1, r2⟩ := ih (k := k + 1) (by omega) (by
        rw [Nat.cast_sub h5]; push_cast at a1 ⊢; linarith) (by
        rw [Nat.cast_sub hle]; push_cast at a2 ⊢; linarith) (h.mul_b1 (by
          rw [← e2, Nat.cast_sub h6]; linarith)) (h.mul_b2 hM0 (by
          rw [← e2, Nat.cast_sub hXY]; linarith)) h8
    exact ⟨⟨hgd, by rwa [S_dig]⟩, r2⟩

end Num

/-- **A double zero slightly below `l`, seen from `l`.** -/
theorem below_state {l x ζ C γ m : ℝ} {n : ℕ} (hb : Bdd H b) (hx0 : 0 < l - ζ) (hl1 : l < 1) (hxl : l - ζ ≤ x)
    (hxl' : x ≤ l) (hm : 0 ≤ m) (hK : ∀ s ∈ Icc (l - ζ) l, m ≤ K b s) (hz : rval b x = 0) (hd : rder b x = 0)
    (hn : n * (ζ / (l - ζ)) ≤ 1 / 2) (hγ : ζ / (l - ζ) * (2 * C) ≤ γ) {k : ℕ} (hk : k ≤ n)
    (hC : Mt H b l k ≤ C) :
    (Wt H b l k - γ ≤ W (dig H b k) l ∧ W (dig H b k) l ≤ Wt H b l k ∧ M (dig H b k) l ≤ Mt H b l k) ∧
      m * (l - x) ≤ 2 * C * l ^ k := by
  have hl0 : 0 < l := by linarith
  have hI : ∀ y ∈ Icc x l, 0 < y ∧ y < 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the derivative increases
  have hmono : MonotoneOn (rder b) (Icc x l) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x l) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    · exact (hasDerivAt_rder hb (hI y hy).1 (hI y hy).2).continuousAt.continuousWithinAt
    · have hy' := interior_subset hy
      exact (hasDerivAt_rder hb (hI y hy').1 (hI y hy').2).differentiableAt.differentiableWithinAt
    · have hy' := interior_subset hy
      rw [(hasDerivAt_rder hb (hI y hy').1 (hI y hy').2).deriv]
      exact hm.trans (hK y ⟨hxl.trans hy'.1, hy'.2⟩)
  -- the distance
  have hdist : m * (l - x) ≤ rder b l := by
    rcases eq_or_lt_of_le hxl' with h | h
    · rw [← h, hd]; simp
    · obtain ⟨y, hy, h2⟩ := exists_hasDerivAt_eq_slope (rder b) (K b) h
        (fun y hy => (hasDerivAt_rder hb (hI y hy).1 (hI y hy).2).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_rder hb (hI y (Ioo_subset_Icc_self hy)).1 (hI y (Ioo_subset_Icc_self hy)).2)
      have hy' := Ioo_subset_Icc_self hy
      have h3 := hK y ⟨hxl.trans hy'.1, hy'.2⟩
      rw [h2, hd, sub_zero, le_div_iff₀ (by linarith)] at h3
      exact h3
  set E := rder b l with hE
  have hE0 : 0 ≤ E := by rw [← hd]; exact hmono ⟨le_rfl, hxl'⟩ ⟨hxl', le_rfl⟩ hxl'
  have hζ : 0 ≤ ζ := by linarith
  -- the value
  have hA : 0 ≤ rval b l ∧ rval b l ≤ ζ / (l - ζ) * E := by
    rcases eq_or_lt_of_le hxl' with h | h
    · have e : rval b l = 0 := by rw [← h]; exact hz
      rw [e]; exact ⟨le_rfl, mul_nonneg (div_nonneg hζ hx0.le) hE0⟩
    · obtain ⟨y, hy, h2⟩ := exists_hasDerivAt_eq_slope (rval b) (fun y => rder b y / y) h
        (fun y hy => (hasDerivAt_rval hb (hI y hy).1 (hI y hy).2).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_rval hb (hI y (Ioo_subset_Icc_self hy)).1 (hI y (Ioo_subset_Icc_self hy)).2)
      have hy' := Ioo_subset_Icc_self hy
      have h3 : 0 ≤ rder b y := by rw [← hd]; exact hmono ⟨le_rfl, hxl'⟩ hy' hy'.1
      have h4 : rder b y ≤ E := hmono hy' ⟨hxl', le_rfl⟩ hy'.2
      have h5 : 0 < y := (hI y hy').1
      have h6 : rval b l = rder b y / y * (l - x) := by
        rw [h2, hz, sub_zero, div_mul_cancel₀ _ (by linarith : l - x ≠ 0)]
      have h7 : rder b y / y ≤ E / (l - ζ) := div_le_div₀ hE0 h4 hx0 (hxl.trans hy'.1)
      rw [h6]
      refine ⟨mul_nonneg (div_nonneg h3 h5.le) (by linarith), ?_⟩
      calc rder b y / y * (l - x) ≤ E / (l - ζ) * ζ :=
            mul_le_mul h7 (by linarith) (by linarith) (div_nonneg hE0 hx0.le)
        _ = _ := by ring
  set A := rval b l with hAdef
  set ρ := ζ / (l - ζ) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hζ hx0.le
  have hpw := pow_pos hl0 k
  have hkA : (k : ℝ) * A ≤ E / 2 := by
    have h2 : (k : ℝ) * A ≤ n * (ρ * E) :=
      mul_le_mul (by exact_mod_cast hk) hA.2 hA.1 (Nat.cast_nonneg n)
    have h3 := mul_le_mul_of_nonneg_right hn hE0
    linarith
  have hM0 := M_nonneg (dig_dig hb k) hl0
  have e1 : Mt H b l k = M (dig H b k) l + (E - k * A) / l ^ k := rfl
  have e2 : Wt H b l k = W (dig H b k) l + A / l ^ k := rfl
  have h2 : 0 ≤ (E - k * A) / l ^ k := div_nonneg (by linarith) hpw.le
  have h3 : E / l ^ k ≤ 2 * C := by
    have h4 : E / l ^ k ≤ 2 * ((E - k * A) / l ^ k) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hpw.le
    linarith
  have h4 : A / l ^ k ≤ γ := by
    calc A / l ^ k ≤ ρ * E / l ^ k := div_le_div_of_nonneg_right hA.2 hpw.le
      _ = ρ * (E / l ^ k) := by ring
      _ ≤ ρ * (2 * C) := mul_le_mul_of_nonneg_left h3 hρ0
      _ ≤ γ := hγ
  have h5 : 0 ≤ A / l ^ k := div_nonneg hA.1 hpw.le
  refine ⟨⟨by linarith, by linarith, by linarith⟩, hdist.trans ?_⟩
  rwa [div_le_iff₀ hpw] at h3

end

end Pronic.Gaps
