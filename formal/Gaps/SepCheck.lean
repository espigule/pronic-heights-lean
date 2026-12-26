import Gaps.Valid

/-!
# The separation at a pattern as a finite computation

Let `g` be the digits of a tip with a pattern at the level `s`, let `d` be the digit before it and `x` the
known digits after it. The digits `g'` of the new double zeros have the weight `1 + W (S g s)`. `Num.sepT`
extends `x` until the following can be verified, for each interval of possible moments of `g'`:

* the double zeros that come from later digits lie closer to the tip (`Num.later`);
* those that come from the same digit, lowered by at least `2`, lie further away;
* those that come from earlier digits avoid a window around the new double zeros (`Num.back`).
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

/-- The parameters of the separation check. -/
structure Par where
  /-- depth of the core check, number of earlier digits, additional digits of `g'` -/
  F : ℕ
  J : ℕ
  nb : ℕ
  /-- a lower bound for the cost of an integer weight -/
  D0 : ℕ
  /-- the factors of the window -/
  mlo : ℕ
  mhi : ℕ
  /-- bounds for the difference of the moments -/
  Lmin : ℕ
  Lmax : ℕ
  /-- the largest digit of a tail, and a bound for the moments of weight at most `Dm + θ` -/
  Dm : ℕ
  Ym : ℕ

/-- Equality of lists of digits. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: x, b :: y => Nat.beq a b && eqL x y
  | _, _ => false

theorem eq_of_eqL : ∀ {x y : List ℕ}, eqL x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h
  | a :: x, b :: y, h => by
    rw [eqL, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eq_of_eqL h.2]

def isIn (L : List (List ℕ)) (x : List ℕ) : Bool := L.any (eqL x)

theorem mem_of_isIn {L : List (List ℕ)} {x : List ℕ} (h : isIn L x = true) : x ∈ L := by
  obtain ⟨y, hy, h1⟩ := List.any_eq_true.1 h
  rwa [eq_of_eqL h1]

namespace Num

variable (N : Num) (p : Par)

def later : List ℕ → ℕ → Bool
  | [], lo => Nat.blt (N.t2 * p.Ym / N.U + 1) lo
  | d :: x, lo => allB d (fun c => N.dead p.F ((c + 1) * N.U + (N.enc x).y1 - N.e)
      ((c + 1) * N.U + (N.enc x).y2) ((N.enc x).q1 + N.b1 * lo / N.U) N.Y) && later x (N.b1 * lo / N.U)

def back : ℕ → St → ℕ → ℕ → Bool
  | 0, _, _, hi => Nat.blt (hi + N.e) p.D0
  | J + 1, s, lo, hi => Nat.blt (hi + N.e) p.D0 ||
      (allB N.B (fun c => N.dead p.F ((c + 1) * N.U + s.y1 - N.e) ((c + 1) * N.U + s.y2) (s.q1 + lo)
        (s.q2 + hi + N.e)) &&
      allB (N.B + 1) (fun d => Nat.blt N.Θ (N.t1 * (d * N.U + s.y1) / N.U) ||
        back J (N.prep d s) (N.t1 * lo / N.U) (N.t2 * hi / N.U + 1)))

/-- All intervals of possible moments of a tail with weight in `[X1, X2]`. -/
def brn (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, X1, X2, a1, a2, f1, f2 =>
      P (a1 + f1 * X1 / N.U) (a2 + (f2 * (X2 + (N.t2 * N.Q / N.U + 1)) / N.U + 1))
  | n + 1, X1, X2, a1, a2, f1, f2 => allB (N.B + 1) fun d =>
      Nat.blt (N.b2 * X2 / N.U + 1) (d * N.U) || (Nat.blt N.Θ (N.b1 * X1 / N.U - d * N.U) ||
        brn P n (N.b1 * X1 / N.U - d * N.U) (mn (N.b2 * X2 / N.U + 1 - d * N.U) N.Θ)
          (a1 + f1 * X1 / N.U) (a2 + (f2 * X2 / N.U + 1)) (N.t1 * f1 / N.U) (N.t2 * f2 / N.U + 1))

def leaf (d : ℕ) (x : List ℕ) (s : St) (m1 m2 : ℕ) : Bool :=
  Nat.ble p.Lmin (m1 - s.q2) && Nat.ble (m2 - s.q1) p.Lmax &&
  N.later p x (p.mlo * (m1 - s.q2) / N.U) &&
  allB (d - 1) (fun c => N.dead p.F ((c + 2) * N.U + s.y1 - N.e) ((c + 2) * N.U + s.y2)
    (s.q1 + p.mlo * (m1 - s.q2) / N.U) (s.q2 + (p.mhi * (m2 - s.q1) / N.U + 1) + N.e)) &&
  N.back p p.J (N.prep d s) (N.t1 * (p.mlo * (m1 - s.q2) / N.U) / N.U)
    (N.t2 * (p.mhi * (m2 - s.q1) / N.U + 1) / N.U + 1)

/-- The check for the tails that begin with the digits `x`. -/
def sepN (d : ℕ) (x : List ℕ) : Bool := !(N.adm (d :: x)) || N.brn (N.leaf p d x (N.enc x)) (x.length + p.nb)
  (N.U + (N.enc x).y1 - N.e) (N.U + (N.enc x).y2) 0 0 N.U N.U

/-- The check for the tails that begin with `x`, by cases if necessary. The cases in the list `exc` are left
out; they are checked separately. -/
def sepT (d : ℕ) (exc : List (List ℕ)) : ℕ → List ℕ → Bool
  | 0, x => isIn exc x || N.sepN p d x
  | f + 1, x => isIn exc x || (N.sepN p d x || allB (N.B + 1) fun k => sepT d exc f (x ++ [k]))

/-- The conditions on the parameters. -/
def parOk : Bool := Nat.blt N.Θ ((p.Dm + 1) * N.t1) && Nat.blt 0 p.Lmin &&
  N.Up.any (fun r => Nat.ble (r.1 * (p.Dm * N.U + N.Θ) + r.2) p.Ym)

/-- The check for all patterns. A pattern is a list of digits; the first one is lowered. -/
def sepAll (f : ℕ) (pats : List (List ℕ)) : Bool := N.parOk p && pats.all fun q => match q with
  | [] => false
  | d :: u => N.sepT p d [] f u

end Num

noncomputable section

/-- The digits from the position `s - 1` on begin with one of the patterns. -/
def Pat (pats : List (List ℕ)) (g : ℕ → ℤ) (s : ℕ) : Prop :=
  1 ≤ s ∧ ∃ q ∈ pats, Starts (S g (s - 1)) q

namespace Num

variable {N : Num} {p : Par} {θ ε t : ℝ}

/-- The parameters bound the real numbers of the statement. -/
structure ParOk (N : Num) (p : Par) (θ t Δ₀ Lmin Lmax μ₁ μ₂ : ℝ) : Prop where
  D0 : (p.D0 : ℝ) ≤ N.U * Δ₀
  mlo : (p.mlo : ℝ) ≤ (1 - μ₁) * N.U
  mhi : (1 + μ₂) * N.U ≤ p.mhi
  Lmin : N.U * Lmin ≤ p.Lmin
  Lmax : (p.Lmax : ℝ) ≤ N.U * Lmax
  L0 : 0 < p.Lmin
  Dm : ∀ (g : ℕ → ℤ), Dig N.B g → W g t ≤ θ → g 0 ≤ p.Dm
  Ym : ∀ g, Dig N.B g → N.U * W g t ≤ p.Dm * N.U + N.Θ → N.U * M g t ≤ p.Ym

theorem Ok.parOk (h : N.Ok θ ε t) (hp : N.parOk p = true) {Δ₀ Lmin Lmax μ₁ μ₂ : ℝ}
    (h1 : (p.D0 : ℝ) ≤ N.U * Δ₀) (h2 : (p.mlo : ℝ) ≤ (1 - μ₁) * N.U) (h3 : (1 + μ₂) * N.U ≤ p.mhi)
    (h4 : N.U * Lmin ≤ p.Lmin) (h5 : (p.Lmax : ℝ) ≤ N.U * Lmax) : N.ParOk p θ t Δ₀ Lmin Lmax μ₁ μ₂ := by
  simp only [Num.parOk, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, Nat.ble_eq] at hp
  obtain ⟨⟨h6, h7⟩, r, hr, h8⟩ := hp
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  refine ⟨h1, h2, h3, h4, h5, h7, fun g hg hW => ?_, fun g hg hW => ?_⟩
  · by_contra hn
    have h9 : ((p.Dm + 1 : ℕ) : ℝ) ≤ g 0 := by exact_mod_cast (by omega : ((p.Dm + 1 : ℕ) : ℤ) ≤ g 0)
    have h10 := W_step hg.bdd h.t0 h.tl
    have h11 := W_nonneg (hg.shift 1) h.t0
    have h12 : (N.Θ : ℝ) < ((p.Dm + 1 : ℕ) : ℝ) * N.t1 := by exact_mod_cast h6
    have h13 : ((p.Dm + 1 : ℕ) : ℝ) * N.t1 ≤ ((p.Dm + 1 : ℕ) : ℝ) * (t * N.U) :=
      mul_le_mul_of_nonneg_left h.ht1 (Nat.cast_nonneg _)
    have h14 : ((p.Dm + 1 : ℕ) : ℝ) * (t * N.U) ≤ N.U * W g t := by
      rw [h10]
      have h15 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hU.le h.t0.le)
      have h16 := mul_nonneg (mul_nonneg hU.le h.t0.le) h11
      linarith
    have h17 := (mul_le_mul_of_nonneg_left hW hU.le).trans h.hΘ
    linarith
  · have h9 := h.up r hr g hg
    have h10 : ((r.1 * (p.Dm * N.U + N.Θ) + r.2 : ℕ) : ℝ) ≤ p.Ym := by exact_mod_cast h8
    push_cast at h10
    linarith [mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) r.1)]

variable {Δ₀ Lmin Lmax μ₁ μ₂ : ℝ}

/-- The weight of a sequence with an integer weight added. -/
theorem add_bounds {N : Num} {t ω y : ℝ} {c y1 y2 : ℕ} {b : ℕ → ℤ} (hU : (0 : ℝ) < N.U) (hb : 0 ≤ W b t)
    (hω0 : 0 ≤ ω) (hω : N.U * ω ≤ N.e) (h1 : (y1 : ℝ) ≤ N.U * y) (h2 : N.U * y ≤ y2)
    (hW : W b t = c + y - ω) :
    ((c * N.U + y1 - N.e : ℕ) : ℝ) ≤ N.U * W b t ∧ N.U * W b t ≤ ((c * N.U + y2 : ℕ) : ℝ) := by
  have e : N.U * W b t = c * N.U + N.U * y - N.U * ω := by rw [hW]; ring
  constructor
  · refine sub_le' (mul_nonneg hU.le hb) ?_
    push_cast; linarith
  · have := mul_nonneg hU.le hω0
    push_cast; linarith

theorem Ok.later_sound (h : N.Ok θ ε t) (hp : N.ParOk p θ t Δ₀ Lmin Lmax μ₁ μ₂) {x : List ℕ} :
    ∀ {G : ℕ → ℤ} {lo : ℕ} {L : ℝ}, Dig N.B G → Tla θ t G → Starts G x → N.later p x lo = true →
      (lo : ℝ) ≤ N.U * L → ∀ (j : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω : ℝ), 1 ≤ j → 1 ≤ c → c ≤ G (j - 1) →
      Dig N.B b → 0 ≤ ω → ω ≤ ε → W b t = c + W (S G j) t - ω → t ^ j * (M b t - M (S G j) t) < L := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  induction x with
  | nil =>
    intro G lo L hG hT _ hl hL j c b ω hj hc hcG hb hω0 hω hW
    rw [later, Nat.blt_eq] at hl
    have h1 : c ≤ p.Dm := hcG.trans (by
      have := hp.Dm (S G (j - 1)) (hG.shift _) (hT _)
      simpa [S] using this)
    have h1' : (c : ℝ) ≤ p.Dm := by exact_mod_cast h1
    have h2 : N.U * W b t ≤ p.Dm * N.U + N.Θ := by
      have h3 := (mul_le_mul_of_nonneg_left (hT j) hU.le).trans h.hΘ
      have h4 := mul_le_mul_of_nonneg_right h1' hU.le
      have h5 := mul_nonneg hU.le hω0
      rw [hW]; linarith
    have h3 := hp.Ym b hb h2
    have h4 := M_nonneg hb h.t0
    have h5 := M_nonneg (hG.shift j) h.t0
    have h6 := h.mul_t2 (mul_nonneg hU.le h4) h3
    have h7 : ((N.t2 * p.Ym / N.U + 1 : ℕ) : ℝ) < lo := by exact_mod_cast hl
    have h8 : t ^ j ≤ t := by
      calc t ^ j ≤ t ^ 1 := pow_le_pow_of_le_one h.t0.le h.tl.le hj
        _ = t := pow_one t
    have h9 : t ^ j * (M b t - M (S G j) t) ≤ t * M b t := by
      have h10 : t ^ j * M b t ≤ t * M b t := mul_le_mul_of_nonneg_right h8 h4
      have h11 : 0 ≤ t ^ j * M (S G j) t := mul_nonneg (pow_nonneg h.t0.le j) h5
      linarith
    have h10 : N.U * (t ^ j * (M b t - M (S G j) t)) < N.U * L := by
      have := mul_le_mul_of_nonneg_left h9 hU.le
      linarith
    exact lt_of_mul_lt_mul_left h10 hU.le
  | cons d x ih =>
    intro G lo L hG hT hs hl hL j c b ω hj hc hcG hb hω0 hω hW
    rw [later, Bool.and_eq_true] at hl
    obtain ⟨hl1, hl2⟩ := hl
    have hlo : ((N.b1 * lo / N.U : ℕ) : ℝ) ≤ N.U * (L / t) :=
      h.mul_b1 (by rw [mul_left_comm, mul_div_cancel₀ _ h.t0.ne']; exact hL)
    rcases Nat.lt_or_eq_of_le hj with hj1 | hj1
    · -- a later digit
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have e : S G (i + 2) = S (S G 1) (i + 1) := by rw [S_S, show 1 + (i + 1) = i + 2 by omega]
      have h1 := ih (hG.shift 1) (hT.shift 1) hs.2 hl2 hlo (i + 1) c b ω (by omega) hc
        (by simpa [S] using hcG) hb hω0 hω (by rw [← e]; exact hW)
      rw [← e, lt_div_iff₀ h.t0] at h1
      calc t ^ (i + 2) * (M b t - M (S G (i + 2)) t)
          = t ^ (i + 1) * (M b t - M (S G (i + 2)) t) * t := by ring
        _ < L := h1
    · -- the first digit
      subst hj1
      have hcd : c ≤ d := by have := hcG; simp only [Nat.sub_self] at this; rwa [hs.1] at this
      obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c = (c' + 1 : ℕ) := ⟨(c - 1).toNat, by omega⟩
      have h1 := allB_iff.1 hl1 c' (by omega)
      have hE := h.enc_sound (hG.shift 1) (hT.shift 1) hs.2
      have hω' := (mul_le_mul_of_nonneg_left hω hU.le).trans h.he
      have hWb := W_nonneg hb h.t0
      obtain ⟨h2, h3⟩ := add_bounds (N := N) (c := c' + 1) hU hWb hω0 hω' hE.1 hE.2.1
        (by rw [hW, hc']; push_cast; ring)
      refine not_le.1 fun hn => ?_
      rw [pow_one] at hn
      refine h.not_dead p.F hb h1 ⟨h2, h3, ?_, h.hY b hb⟩
      have h4 : L / t ≤ M b t - M (S G 1) t := by rw [div_le_iff₀ h.t0]; linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hU.le
      have h6 := hE.2.2.1
      push_cast at hlo ⊢
      linarith

theorem Ok.back_sound (h : N.Ok θ ε t) (hp : N.ParOk p θ t Δ₀ Lmin Lmax μ₁ μ₂) {g : ℕ → ℤ} (hg : Dig N.B g)
    (hT : Tl θ t g) (hcost : ∀ (k : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω : ℝ), 1 ≤ k → 1 ≤ c → Dig N.B b → 0 ≤ ω →
      ω ≤ ε → W b t = c + W (S g k) t - ω → Δ₀ ≤ M b t - M (S g k) t) {J : ℕ} :
    ∀ {k : ℕ} {s : St} {lo hi : ℕ} {l₁ l₂ : ℝ}, 1 ≤ k → InSt N t (S g k) s → N.back p J s lo hi = true →
      (lo : ℝ) ≤ N.U * l₁ → N.U * l₂ ≤ hi → 0 ≤ l₂ → ∀ (j : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω e : ℝ), j < k → 1 ≤ c →
      c ≤ g (k - j - 1) → Dig N.B b → 0 ≤ ω → ω ≤ ε → 0 ≤ e → e ≤ ε → W b t = c + W (S g (k - j)) t - ω →
      ¬ (t ^ j * l₁ ≤ M b t - M (S g (k - j)) t - e ∧ M b t - M (S g (k - j)) t - e ≤ t ^ j * l₂) := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  -- the closing condition
  have hclose : ∀ {k hi : ℕ} {l₂ : ℝ}, N.U * l₂ ≤ hi → 0 ≤ l₂ → hi + N.e < p.D0 →
      ∀ (j : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω e : ℝ), j < k → 1 ≤ c → Dig N.B b → 0 ≤ ω → ω ≤ ε → e ≤ ε →
      W b t = c + W (S g (k - j)) t - ω → ¬ (M b t - M (S g (k - j)) t - e ≤ t ^ j * l₂) := by
    intro k hi l₂ hhi hl2 hlt j c b ω e hj hc hb hω0 hω he hW hcon
    have h1 := hcost (k - j) c b ω (by omega) hc hb hω0 hω hW
    have h2 : t ^ j * l₂ ≤ l₂ := mul_le_of_le_one_left hl2 (pow_le_one₀ h.t0.le h.tl.le)
    have h3 : ((hi + N.e : ℕ) : ℝ) < p.D0 := by exact_mod_cast hlt
    push_cast at h3
    have h4 : N.U * Δ₀ ≤ N.U * (l₂ + e) := mul_le_mul_of_nonneg_left (by linarith) hU.le
    have h5 := (mul_le_mul_of_nonneg_left he hU.le).trans h.he
    have h6 := hp.D0
    linarith
  induction J with
  | zero =>
    intro k s lo hi l₁ l₂ hk hs hb' hlo hhi hl2 j c b ω e hj hc hcg hb hω0 hω he0 he hW hcon
    rw [back, Nat.blt_eq] at hb'
    exact hclose hhi hl2 hb' j c b ω e hj hc hb hω0 hω he hW hcon.2
  | succ J ih =>
    intro k s lo hi l₁ l₂ hk hs hb' hlo hhi hl2 j c b ω e hj hc hcg hb hω0 hω he0 he hW hcon
    rw [back, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at hb'
    rcases hb' with hb' | ⟨hb1, hb2⟩
    · exact hclose hhi hl2 hb' j c b ω e hj hc hb hω0 hω he hW hcon.2
    cases j with
    | zero =>
      -- the same digit
      simp only [Nat.sub_zero, pow_zero, one_mul] at hcg hW hcon
      have hcB : c ≤ N.B := hcg.trans (hg _).2
      obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c = (c' + 1 : ℕ) := ⟨(c - 1).toNat, by omega⟩
      have h1 := allB_iff.1 hb1 c' (by omega)
      have hω' := (mul_le_mul_of_nonneg_left hω hU.le).trans h.he
      obtain ⟨h2, h3⟩ := add_bounds (N := N) (c := c' + 1) hU (W_nonneg hb h.t0) hω0 hω' hs.1 hs.2.1
        (by rw [hW, hc']; push_cast; ring)
      refine h.not_dead p.F hb h1 ⟨h2, h3, ?_, ?_⟩
      · have h4 := mul_le_mul_of_nonneg_left hcon.1 hU.le
        have h5 := hs.2.2.1
        have h6 := mul_nonneg hU.le he0
        push_cast; linarith
      · have h4 := mul_le_mul_of_nonneg_left hcon.2 hU.le
        have h5 := hs.2.2.2
        have h6 := (mul_le_mul_of_nonneg_left he hU.le).trans h.he
        push_cast; linarith
    | succ j =>
      -- an earlier digit
      obtain ⟨d, hdB, hgd⟩ := dig_toNat hg (k - 1)
      have h1 := allB_iff.1 hb2 d hdB
      have e1 : S (S g (k - 1)) 1 = S g k := by rw [S_S, Nat.sub_add_cancel hk]
      have h0 : S g (k - 1) 0 = d := by simpa [S] using hgd
      have hin := h.prep_sound (hg.shift (k - 1)) h0 (by rw [e1]; exact hs) (hT (k - 1) (by omega))
      rw [Bool.or_eq_true, Nat.blt_eq] at h1
      rcases h1 with h1 | h1
      · have h2 := hin.1
        have h3 := (mul_le_mul_of_nonneg_left (hT (k - 1) (by omega)) hU.le).trans h.hΘ
        have h4 : ((N.t1 * (d * N.U + s.y1) / N.U : ℕ) : ℝ) ≤ N.Θ := h2.trans h3
        exact absurd (by exact_mod_cast h4) (not_le.2 h1)
      · have e2 : k - (j + 1) = k - 1 - j := by omega
        rw [e2] at hcg hW hcon
        refine ih (k := k - 1) (l₁ := t * l₁) (l₂ := t * l₂) (by omega) hin h1 ?_ ?_ (mul_nonneg h.t0.le hl2)
          j c b ω e (by omega) hc hcg hb hω0 hω he0 he hW ?_
        · have := h.mul_t1 hlo
          linarith
        · have := h.mul_t2 (mul_nonneg hU.le hl2) hhi
          linarith
        · rw [pow_succ, mul_assoc, mul_assoc] at hcon
          exact hcon

theorem Ok.brn_sound (h : N.Ok θ ε t) {P : ℕ → ℕ → Bool} {n : ℕ} : ∀ {g : ℕ → ℤ} {X1 X2 a1 a2 f1 f2 : ℕ}
    {A φ : ℝ}, Dig N.B g → Tl θ t g → (X1 : ℝ) ≤ N.U * W g t → N.U * W g t ≤ X2 → (a1 : ℝ) ≤ N.U * A →
    N.U * A ≤ a2 → 0 ≤ φ → (f1 : ℝ) ≤ N.U * φ → N.U * φ ≤ f2 → N.brn P n X1 X2 a1 a2 f1 f2 = true →
    ∃ m1 m2, P m1 m2 = true ∧ (m1 : ℝ) ≤ N.U * (A + φ * M g t) ∧ N.U * (A + φ * M g t) ≤ m2 := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  -- products of bounds
  have hlow : ∀ {a b : ℕ} {φ y : ℝ}, 0 ≤ φ → (a : ℝ) ≤ N.U * φ → (b : ℝ) ≤ N.U * y →
      ((a * b / N.U : ℕ) : ℝ) ≤ N.U * (φ * y) := fun {a b φ y} hφ ha hb => by
    refine div_le' h.U0 ?_
    push_cast
    have := mul_le_mul ha hb (Nat.cast_nonneg _) (mul_nonneg hU.le hφ)
    linarith
  have hupp : ∀ {a b : ℕ} {φ y : ℝ}, 0 ≤ y → N.U * φ ≤ a → N.U * y ≤ b →
      N.U * (φ * y) ≤ ((a * b / N.U + 1 : ℕ) : ℝ) := fun {a b φ y} hy ha hb => by
    refine le_div' h.U0 ?_
    push_cast
    have := mul_le_mul ha hb (mul_nonneg hU.le hy) (Nat.cast_nonneg _)
    linarith
  induction n with
  | zero =>
    intro g X1 X2 a1 a2 f1 f2 A φ hg hT h1 h2 h3 h4 hφ h5 h6 hb
    rw [brn] at hb
    refine ⟨_, _, hb, ?_, ?_⟩
    · have h7 := hlow hφ h5 (h1.trans (mul_le_mul_of_nonneg_left (W_le_M hg h.t0 h.tl) hU.le))
      push_cast at h7 ⊢
      linarith
    · have h8 := M_le_of_tail' hg (fun k => by rw [S_S]; exact hT _ (by omega)) h.t0 h.tl
      have h9 : 0 ≤ θ / (1 - t) := by
        have h10 := W_nonneg (hg.shift 1) h.t0
        exact div_nonneg (h10.trans (hT 1 le_rfl)) (by linarith [h.tl])
      have h10 := h.mul_t2 (mul_nonneg hU.le h9) h.hQ
      have h11 : N.U * M g t ≤ ((X2 + (N.t2 * N.Q / N.U + 1) : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left h8 hU.le
        push_cast at h10 ⊢
        linarith
      have h12 := hupp (M_nonneg hg h.t0) h6 h11
      push_cast at h12 ⊢
      linarith
  | succ n ih =>
    intro g X1 X2 a1 a2 f1 f2 A φ hg hT h1 h2 h3 h4 hφ h5 h6 hb
    rw [brn] at hb
    obtain ⟨d, hdB, hgd⟩ := dig_toNat hg 0
    have h7 := allB_iff.1 hb d hdB
    have hW := W_step hg.bdd h.t0 h.tl
    have hM := M_step hg.bdd h.t0 h.tl
    have hd' : ((g 0 : ℤ) : ℝ) = d := by rw [hgd]; simp
    rw [hd'] at hW
    have hW0 := W_nonneg (hg.shift 1) h.t0
    have e1 : N.U * W g t = t * (N.U * d + N.U * W (S g 1) t) := by rw [hW]; ring
    have a1' : ((N.b1 * X1 / N.U : ℕ) : ℝ) ≤ N.U * d + N.U * W (S g 1) t := h.mul_b1 (by rw [← e1]; exact h1)
    have a2' : N.U * d + N.U * W (S g 1) t ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) :=
      h.mul_b2 (by positivity) (by rw [← e1]; exact h2)
    have hle : d * N.U ≤ N.b2 * X2 / N.U + 1 := by
      have : ((d * N.U : ℕ) : ℝ) ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) := by
        push_cast at a2' ⊢
        linarith [mul_nonneg hU.le hW0]
      exact_mod_cast this
    have a3 : ((N.b1 * X1 / N.U - d * N.U : ℕ) : ℝ) ≤ N.U * W (S g 1) t :=
      sub_le' (mul_nonneg hU.le hW0) (by push_cast at a1' ⊢; linarith)
    have hΘ := (mul_le_mul_of_nonneg_left (hT 1 le_rfl) hU.le).trans h.hΘ
    rw [Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq] at h7
    rcases h7 with h7 | h7 | h7
    · exact absurd hle (not_le.2 h7)
    · exact absurd (by exact_mod_cast a3.trans hΘ) (not_le.2 h7)
    · have a4 : N.U * W (S g 1) t ≤ ((mn (N.b2 * X2 / N.U + 1 - d * N.U) N.Θ : ℕ) : ℝ) := by
        rw [mn_eq, Nat.cast_min]
        refine le_min ?_ hΘ
        rw [Nat.cast_sub hle]; push_cast at a2' ⊢; linarith
      obtain ⟨m1, m2, hP, h8, h9⟩ := ih (A := A + φ * W g t) (φ := t * φ) (hg.shift 1)
        (fun k hk => by rw [S_S]; exact hT _ (by omega)) a3 a4
        (by have := hlow hφ h5 h1; push_cast at this ⊢; linarith)
        (by have := hupp (W_nonneg hg h.t0) h6 h2; push_cast at this ⊢; linarith)
        (mul_nonneg h.t0.le hφ) (by have := h.mul_t1 h5; linarith)
        (by have := h.mul_t2 (mul_nonneg hU.le hφ) h6; linarith) h7
      have e2 : A + φ * W g t + t * φ * M (S g 1) t = A + φ * M g t := by rw [hM]; ring
      rw [e2] at h8 h9
      exact ⟨m1, m2, hP, h8, h9⟩

end Num

end

end Pronic.Gaps
