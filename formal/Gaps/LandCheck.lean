import Gaps.SepSound

/-!
# The cost of an integer weight, and the new patterns, as finite computations

* `Num.costAll`: if the weight of `b` exceeds that of a tail `g` by a positive integer, then its moment
  is larger by a fixed amount.
* `Num.landAll`: if a pattern is the last one of a tail, then the digits of the new double zeros contain
  a pattern again.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

namespace Num

variable (N : Num)

/-! ### Definitions -/

def costN (F D0 cmax : ℕ) (x : List ℕ) : Bool :=
  allB cmax fun c => N.dead F ((c + 1) * N.U + (N.enc x).y1 - N.e) ((c + 1) * N.U + (N.enc x).y2 + N.e) 0
    ((N.enc x).q2 + D0)

def costT (F D0 cmax : ℕ) : ℕ → List ℕ → Bool
  | 0, x => !(N.adm x) || N.costN F D0 cmax x
  | f + 1, x => !(N.adm x) || (N.costN F D0 cmax x || allB (N.B + 1) fun k => costT F D0 cmax f (x ++ [k]))

/-- `m` is the number of remainders that are known to be small after the first `f` digits. -/
def costAll (F D0 cmax f m : ℕ) : Bool :=
  Nat.ble (N.U * N.Θ + N.upC (m + 1) * (N.U - N.t2)) (N.Q * (N.U - N.t2)) &&
  Nat.blt (N.B * N.t2 * N.U + N.e * (N.U - N.t2)) ((cmax + 1) * N.U * (N.U - N.t2)) &&
  N.costT F D0 cmax f []

def isPre : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: r => Nat.beq a b && isPre p r

/-- A pattern at a level `≥ lev` ends with the last digit. All lists are reversed. -/
def patEnd (rps : List (List ℕ)) (lev n : ℕ) (rw : List ℕ) : Bool :=
  rps.any fun q => Nat.ble (lev + q.length) (n + 1) && isPre q rw

/-- Every tail with weight in `[X1, X2]` contains a pattern at a level `≥ lev`. -/
def closes (rps : List (List ℕ)) (lev lim : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, n, rw, X1, X2 => patEnd rps lev n rw || (Nat.ble (X2 - X1) lim && allB (N.B + 1) fun d =>
      Nat.blt (N.b2 * X2 / N.U + 1) (d * N.U) || (Nat.blt N.Θ (N.b1 * X1 / N.U - d * N.U) ||
        closes rps lev lim f (n + 1) (d :: rw) (N.b1 * X1 / N.U - d * N.U)
          (mn (N.b2 * X2 / N.U + 1 - d * N.U) N.Θ)))

/-- The bounds from reversed digits; `true` if the digits are impossible. -/
def goR (k : St → Bool) : List ℕ → St → Bool
  | [], s => k s
  | d :: rx, s => !(Nat.ble (N.prep d s).y1 N.Θ) || goR k rx (N.prep d s)

def landN (rps : List (List ℕ)) (lev lim F d : ℕ) (rx : List ℕ) : Bool :=
  patEnd rps 1 rx.length rx || N.goR (fun s => !(Nat.ble (N.prep d s).y1 N.Θ) ||
    N.closes rps lev lim F 0 [] (N.U + s.y1 - N.e) (N.U + s.y2)) rx N.st0

/-- The check for the tails whose digits begin with `rx` in reversed order, by cases if necessary. The cases
in the list `exc` are left out; they are checked separately. -/
def landT (rps : List (List ℕ)) (lev lim F d : ℕ) (exc : List (List ℕ)) : ℕ → List ℕ → Bool
  | 0, rx => isIn exc rx || N.landN rps lev lim F d rx
  | f + 1, rx => isIn exc rx || (N.landN rps lev lim F d rx ||
      allB (N.B + 1) fun k => landT rps lev lim F d exc f (k :: rx))

def landAll (pats rps : List (List ℕ)) (lev lim F f : ℕ) : Bool := pats.all fun q => match q with
  | [] => false
  | d :: u => N.landT rps lev lim F d [] f u.reverse

end Num

noncomputable section

theorem M_le_of_tailTo {B : ℤ} {θ t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hθ : 0 ≤ θ) (m : ℕ) : ∀ {g : ℕ → ℤ},
    Dig B g → (∀ k ≤ m, W (S g k) t ≤ θ) → M g t ≤ θ / (1 - t) + t ^ (m + 1) * (XM B t / (1 - t)) := by
  have h2 : 0 < 1 - t := by linarith
  have e : θ / (1 - t) = θ + t * (θ / (1 - t)) := by field_simp; ring
  induction m with
  | zero =>
    intro g hg hT
    have h3 := hT 0 le_rfl
    rw [S_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left (M_le (hg.shift 1) h0 h1) h0.le
    have h5 : 0 ≤ t * (θ / (1 - t)) := by positivity
    rw [M_step hg.bdd h0 h1, e, zero_add, pow_one]
    linarith
  | succ m ih =>
    intro g hg hT
    have h3 := hT 0 (Nat.zero_le _)
    rw [S_zero] at h3
    have h4 := mul_le_mul_of_nonneg_left (ih (hg.shift 1) fun k hk => by
      rw [S_S]; exact hT _ (by omega)) h0.le
    rw [M_step hg.bdd h0 h1, e, pow_succ' t (m + 1)]
    linarith

namespace Num

variable {N : Num} {θ ε t : ℝ}

/-! ### The cost -/

theorem Ok.enc_sound_to (h : N.Ok θ ε t) {x : List ℕ} : ∀ {g : ℕ → ℤ}, Dig N.B g →
    (∀ k ≤ x.length, W (S g k) t ≤ θ) → N.U * M (S g x.length) t ≤ N.Q → Starts g x →
    InSt N t g (N.enc x) ∧ N.adm x = true := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  induction x with
  | nil =>
    intro g hg hT hQ _
    refine ⟨⟨by simpa [enc, st0] using mul_nonneg hU.le (W_nonneg hg h.t0), ?_,
      by simpa [enc, st0] using mul_nonneg hU.le (M_nonneg hg h.t0), hQ⟩, rfl⟩
    exact (mul_le_mul_of_nonneg_left (hT 0 le_rfl) hU.le).trans h.hΘ
  | cons d x ih =>
    intro g hg hT hQ hs
    have h1 := hT 0 (Nat.zero_le _)
    rw [S_zero] at h1
    obtain ⟨h2, h3⟩ := ih (hg.shift 1) (fun k hk => by
      rw [S_S]; exact hT _ (by simp only [List.length_cons]; omega)) (by
      rw [S_S, Nat.add_comm]; exact hQ) hs.2
    have h4 := h.prep_sound hg hs.1 h2 h1
    refine ⟨h4, ?_⟩
    rw [adm, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨?_, h3⟩
    exact_mod_cast h4.1.trans ((mul_le_mul_of_nonneg_left h1 hU.le).trans h.hΘ)

theorem Ok.pow_upC (h : N.Ok θ ε t) (J : ℕ) : t ^ J * N.Y ≤ N.upC J := by
  induction J with
  | zero => simp [upC]
  | succ J ih =>
    have h1 := h.mul_t2 (mul_nonneg (pow_nonneg h.t0.le J) (Nat.cast_nonneg _)) ih
    rw [upC, pow_succ', mul_assoc]
    exact h1

/-- **Soundness of the cost check.** -/
theorem Ok.cost_sound (h : N.Ok θ ε t) (hθ0 : 0 ≤ θ) {F D0 cmax f m : ℕ} (hc : N.costAll F D0 cmax f m = true)
    {Δ₀ : ℝ} (hD : N.U * Δ₀ ≤ D0) {g b : ℕ → ℤ} (hg : Dig N.B g) (hb : Dig N.B b)
    (hT : ∀ k ≤ f + m, W (S g k) t ≤ θ) {c : ℤ} (hc1 : 1 ≤ c) {ω : ℝ} (hω : |ω| ≤ ε)
    (hW : W b t = c + W g t + ω) : Δ₀ ≤ M b t - M g t := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  rw [costAll, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have ht2 : (N.t2 : ℝ) < N.U := by
    by_contra hn
    have h4 : N.U - N.t2 = 0 := Nat.sub_eq_zero_of_le (by exact_mod_cast not_lt.1 hn)
    rw [h4] at h2
    simp at h2
  have ht2' : N.t2 ≤ N.U := by exact_mod_cast ht2.le
  have hd : (0 : ℝ) < N.U - N.t2 := by linarith
  have hd1 : (N.U : ℝ) - N.t2 ≤ N.U * (1 - t) := by linarith [h.ht2]
  have h1t : 0 < 1 - t := by linarith [h.tl]
  have hω1 := abs_le.1 hω
  have hωe : N.U * |ω| ≤ N.e := (mul_le_mul_of_nonneg_left hω hU.le).trans h.he
  -- the integer is small
  have hcm : c ≤ cmax := by
    by_contra hn
    have h4 : ((cmax + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ((cmax + 1 : ℕ) : ℤ) ≤ c)
    have h5 := W_le hb h.t0 h.tl
    have h6 := W_nonneg hg h.t0
    have h7 : ((N.B * N.t2 * N.U + N.e * (N.U - N.t2) : ℕ) : ℝ)
        < (((cmax + 1) * N.U * (N.U - N.t2) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub ht2'] at h7
    have h8 : N.U * W b t * (N.U - N.t2) ≤ N.B * N.t2 * N.U := by
      have h9 : W b t * (1 - t) ≤ N.B * t := by
        have : XM N.B t * (1 - t) = N.B * t := by
          rw [XM, div_mul_cancel₀ _ h1t.ne']; norm_cast
        rw [← this]; exact mul_le_mul_of_nonneg_right h5 h1t.le
      have h10 := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hU.le (W_nonneg hb h.t0))
      have h11 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hU.le hU.le)
      have h12 := mul_le_mul_of_nonneg_left h.ht2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) N.B) hU.le)
      linarith
    have h9 : ((cmax + 1 : ℕ) : ℝ) * N.U - N.e ≤ N.U * W b t := by
      rw [hW]
      have h10 := mul_le_mul_of_nonneg_left h4 hU.le
      have h11 := mul_nonneg hU.le h6
      have h12 := mul_le_mul_of_nonneg_left (neg_abs_le ω) hU.le
      linarith
    have h10 := mul_le_mul_of_nonneg_right h9 hd.le
    push_cast at h10
    linarith
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c = (c' + 1 : ℕ) := ⟨(c - 1).toNat, by omega⟩
  -- the moment of the remaining digits
  have hrest : ∀ n ≤ f, N.U * M (S g n) t ≤ N.Q := fun n hn => by
    have h4 := M_le_of_tailTo h.t0 h.tl hθ0 m (hg.shift n) fun k hk => by rw [S_S]; exact hT _ (by omega)
    have h5 : N.U * (XM N.B t / (1 - t)) ≤ N.Y := by
      -- the constant sequence attains the bound
      have h6 : M (fun _ => (N.B : ℤ)) t = XM N.B t / (1 - t) := by
        rw [M_eq_tsum (B := N.B) (fun _ => by simp) h.t0 h.tl]
        have h7 := ((hasSum_succ_geom h.t0 h.tl).mul_left ((N.B : ℝ) * t)).tsum_eq
        rw [XM, div_div]
        push_cast
        have h8 : (N.B : ℝ) * t / ((1 - t) * (1 - t)) = N.B * t * (1 / (1 - t) ^ 2) := by
          rw [pow_two, mul_one_div]
        rw [h8, ← h7]
        exact tsum_congr fun k => by ring
      rw [← h6]
      exact h.hY _ fun _ => ⟨by simp, le_rfl⟩
    have h6 : ((N.U * N.Θ + N.upC (m + 1) * (N.U - N.t2) : ℕ) : ℝ) ≤ ((N.Q * (N.U - N.t2) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub ht2'] at h6
    have h7 := h.pow_upC (m + 1)
    have h8 : N.U * (θ / (1 - t)) * (N.U - N.t2) ≤ N.U * N.Θ := by
      have h9 : N.U * (θ / (1 - t)) * (N.U * (1 - t)) = N.U * (N.U * θ) := by field_ring
      have h10 := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hU.le (div_nonneg hθ0 h1t.le))
      have h11 := mul_le_mul_of_nonneg_left h.hΘ hU.le
      linarith
    have h9 : N.U * M (S g n) t ≤ N.U * (θ / (1 - t)) + N.upC (m + 1) := by
      have h10 := mul_le_mul_of_nonneg_left h4 hU.le
      have h11 := mul_le_mul_of_nonneg_left h5 (pow_nonneg h.t0.le (m + 1))
      linarith
    have h10 : N.U * M (S g n) t * (N.U - N.t2) ≤ N.Q * (N.U - N.t2) := by
      have := mul_le_mul_of_nonneg_right h9 hd.le
      linarith
    exact le_of_mul_le_mul_right h10 hd
  -- the node
  have node : ∀ x : List ℕ, InSt N t g (N.enc x) → N.costN F D0 cmax x = true → Δ₀ ≤ M b t - M g t := by
    intro x hx hn
    have h4 := allB_iff.1 hn c' (by omega)
    by_contra hcon
    rw [not_le] at hcon
    refine h.not_dead F hb h4 ⟨?_, ?_, by simpa using mul_nonneg hU.le (M_nonneg hb h.t0), ?_⟩
    · refine sub_le' (mul_nonneg hU.le (W_nonneg hb h.t0)) ?_
      have h5 := hx.1
      have h6 := mul_le_mul_of_nonneg_left (neg_abs_le ω) hU.le
      rw [hW, hc']; push_cast; linarith
    · have h5 := hx.2.1
      have h6 := mul_le_mul_of_nonneg_left (le_abs_self ω) hU.le
      rw [hW, hc']; push_cast; linarith
    · have h5 := hx.2.2.2
      have h6 := mul_le_mul_of_nonneg_left hcon.le hU.le
      push_cast; linarith
  -- the tree
  have tree : ∀ k : ℕ, ∀ x : List ℕ, x.length + k = f → Starts g x → N.costT F D0 cmax k x = true →
      Δ₀ ≤ M b t - M g t := by
    intro k
    induction k with
    | zero =>
      intro x hx hs hn
      obtain ⟨h4, h5⟩ := h.enc_sound_to (x := x) hg (fun k hk => hT k (by omega)) (hrest _ (by omega)) hs
      rw [costT, h5] at hn
      exact node x h4 (by simpa using hn)
    | succ k ih =>
      intro x hx hs hn
      obtain ⟨h4, h5⟩ := h.enc_sound_to (x := x) hg (fun k hk => hT k (by omega)) (hrest _ (by omega)) hs
      rw [costT, h5] at hn
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hn
      rcases hn with hn | hn
      · exact node x h4 hn
      · obtain ⟨d, hdB, hd⟩ := dig_toNat hg x.length
        exact ih (x ++ [d]) (by simp only [List.length_append, List.length_singleton]; omega)
          (Starts.append.2 ⟨hs, by simpa [S] using hd, trivial⟩) (allB_iff.1 hn d hdB)
  exact tree f [] (by simp) trivial h3

end Num

end

end Pronic.Gaps
