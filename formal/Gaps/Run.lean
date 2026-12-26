import Gaps.FirstTip
import Gaps.LandSound
import Gaps.KCheck

/-!
# The first digits as a finite computation

* `Num.run`: a digit sequence with a given weight and moment begins with the given digits.
* `Num.runP`: the weight and the moment that remain after the given digits.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

namespace Num

variable (N : Num)

def run (F : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | p :: ps, X1, X2, Y1, Y2 => allB (N.B + 1) (fun d => Nat.beq d p || (Nat.blt (N.b2 * X2 / N.U + 1) (d * N.U) ||
      N.dead F (N.b1 * X1 / N.U - d * N.U) (N.b2 * X2 / N.U + 1 - d * N.U)
        (N.b1 * (Y1 - X2) / N.U) (N.b2 * (Y2 - X1) / N.U + 1))) &&
      run F ps (N.b1 * X1 / N.U - p * N.U) (N.b2 * X2 / N.U + 1 - p * N.U)
        (N.b1 * (Y1 - X2) / N.U) (N.b2 * (Y2 - X1) / N.U + 1)

def runP (k : ℕ → ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], X1, X2, Y1, Y2 => k X1 X2 Y1 Y2
  | p :: ps, X1, X2, Y1, Y2 => Nat.ble (p * N.U) (N.b1 * X1 / N.U) && Nat.ble X2 Y1 &&
      runP k ps (N.b1 * X1 / N.U - p * N.U) (N.b2 * X2 / N.U + 1 - p * N.U)
        (N.b1 * (Y1 - X2) / N.U) (N.b2 * (Y2 - X1) / N.U + 1)

/-- The final intervals lie in the given ones. -/
def within (w1 w2 m1 m2 X1 X2 Y1 Y2 : ℕ) : Bool :=
  Nat.ble w1 X1 && Nat.ble X2 w2 && Nat.ble m1 Y1 && Nat.ble Y2 m2

end Num

noncomputable section

/-- The weight and the moment that remain at `t` after the degree `k`. -/
def Wt (H : ℕ) (a : ℕ → ℤ) (t : ℝ) (k : ℕ) : ℝ := W (dig H a k) t + rval a t / t ^ k

def Mt (H : ℕ) (a : ℕ → ℤ) (t : ℝ) (k : ℕ) : ℝ := M (dig H a k) t + (rder a t - k * rval a t) / t ^ k

variable {H : ℕ} {a : ℕ → ℤ} {t : ℝ}

theorem Wt_succ (ha : Bdd H a) (h0 : 0 < t) (h1 : t < 1) (k : ℕ) :
    Wt H a t k = t * (dig H a k 0 + Wt H a t (k + 1)) := by
  have h2 := W_step (dig_dig ha k).bdd h0 h1
  rw [S_dig] at h2
  have hp := pow_pos h0 k
  rw [Wt, h2, Wt, pow_succ]
  field_simp
  ring

theorem Mt_succ (ha : Bdd H a) (h0 : 0 < t) (h1 : t < 1) (k : ℕ) :
    Mt H a t k = Wt H a t k + t * Mt H a t (k + 1) := by
  have h2 := M_step (dig_dig ha k).bdd h0 h1
  rw [S_dig] at h2
  have hp := pow_pos h0 k
  rw [Mt, h2, Wt, Mt, pow_succ]
  push_cast
  field_simp
  ring

namespace Num

variable {N : Num} {θ ε : ℝ}

/-- **Soundness of `run`.** -/
theorem Ok.run_sound (h : N.Ok θ ε t) {F : ℕ} {ps : List ℕ} : ∀ {g : ℕ → ℤ} {X1 X2 Y1 Y2 : ℕ}, Dig N.B g →
    In N t g X1 X2 Y1 Y2 → N.run F ps X1 X2 Y1 Y2 = true → Starts g ps := by
  induction ps with
  | nil => intro g X1 X2 Y1 Y2 _ _ _; trivial
  | cons p ps ih =>
    intro g X1 X2 Y1 Y2 hg hi hr
    rw [run, Bool.and_eq_true] at hr
    obtain ⟨h1, h2⟩ := hr
    obtain ⟨d, hdB, hgd⟩ := dig_toNat hg 0
    obtain ⟨h3, h4⟩ := h.step hg hi hgd
    have h5 := allB_iff.1 h1 d hdB
    rw [Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h5
    rcases h5 with h5 | h5 | h5
    · rw [h5] at hgd h4
      exact ⟨hgd, ih (hg.shift 1) h4 h2⟩
    · exact absurd h5 h3
    · exact absurd h4 (h.not_dead F (hg.shift 1) h5)

/-- **Soundness of `runP`.** -/
theorem Ok.runP_sound (h : N.Ok θ ε t) (ha : Bdd H a) {K : ℕ → ℕ → ℕ → ℕ → Bool} {ps : List ℕ} :
    ∀ {k X1 X2 Y1 Y2 : ℕ}, Starts (dig H a k) ps → (X1 : ℝ) ≤ N.U * Wt H a t k → N.U * Wt H a t k ≤ X2 →
      (Y1 : ℝ) ≤ N.U * Mt H a t k → N.U * Mt H a t k ≤ Y2 → N.runP K ps X1 X2 Y1 Y2 = true →
      ∃ X1' X2' Y1' Y2' : ℕ, K X1' X2' Y1' Y2' = true ∧ (X1' : ℝ) ≤ N.U * Wt H a t (k + ps.length) ∧
        N.U * Wt H a t (k + ps.length) ≤ X2' ∧ (Y1' : ℝ) ≤ N.U * Mt H a t (k + ps.length) ∧
        N.U * Mt H a t (k + ps.length) ≤ Y2' := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  induction ps with
  | nil => intro k X1 X2 Y1 Y2 _ h1 h2 h3 h4 hr; exact ⟨X1, X2, Y1, Y2, hr, h1, h2, h3, h4⟩
  | cons p ps ih =>
    intro k X1 X2 Y1 Y2 hs h1 h2 h3 h4 hr
    rw [runP, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hr
    obtain ⟨⟨h5, h6⟩, h7⟩ := hr
    have hW := Wt_succ ha h.t0 h.tl k
    have hM := Mt_succ ha h.t0 h.tl k
    have hd : ((dig H a k 0 : ℤ) : ℝ) = p := by rw [hs.1]; simp
    rw [hd] at hW
    have e1 : N.U * Wt H a t k = t * (N.U * p + N.U * Wt H a t (k + 1)) := by rw [hW]; ring
    have e2 : N.U * Mt H a t k - N.U * Wt H a t k = t * (N.U * Mt H a t (k + 1)) := by rw [hM]; ring
    have a1 : ((N.b1 * X1 / N.U : ℕ) : ℝ) ≤ N.U * p + N.U * Wt H a t (k + 1) :=
      h.mul_b1 (by rw [← e1]; exact h1)
    have h5' : ((p * N.U : ℕ) : ℝ) ≤ ((N.b1 * X1 / N.U : ℕ) : ℝ) := by exact_mod_cast h5
    have hW0 : 0 ≤ N.U * Wt H a t (k + 1) := by push_cast at h5' a1; linarith
    have a2 : N.U * p + N.U * Wt H a t (k + 1) ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) :=
      h.mul_b2 (by positivity) (by rw [← e1]; exact h2)
    have h6' : (X2 : ℝ) ≤ Y1 := by exact_mod_cast h6
    have hM0 : 0 ≤ N.U * Mt H a t (k + 1) := by
      have h8 : 0 ≤ t * (N.U * Mt H a t (k + 1)) := by rw [← e2]; linarith
      exact nonneg_of_mul_nonneg_right h8 h.t0
    have hle : p * N.U ≤ N.b2 * X2 / N.U + 1 := by
      have : ((p * N.U : ℕ) : ℝ) ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) := by
        push_cast at a2 ⊢
        linarith
      exact_mod_cast this
    have hXY : X1 ≤ Y2 := by
      have : (X1 : ℝ) ≤ Y2 := by linarith
      exact_mod_cast this
    have hs2 : Starts (dig H a (k + 1)) ps := by have := hs.2; rwa [S_dig] at this
    obtain ⟨X1', X2', Y1', Y2', b1, b2, b3, b4, b5⟩ := ih (k := k + 1) hs2 (by
        rw [Nat.cast_sub h5]; push_cast at a1 ⊢; linarith) (by
        rw [Nat.cast_sub hle]; push_cast at a2 ⊢; linarith) (h.mul_b1 (by
          rw [← e2, Nat.cast_sub h6]; linarith)) (h.mul_b2 hM0 (by
          rw [← e2, Nat.cast_sub hXY]; linarith)) h7
    have e3 : k + 1 + ps.length = k + (p :: ps).length := by simp only [List.length_cons]; omega
    rw [e3] at b2 b3 b4 b5
    exact ⟨X1', X2', Y1', Y2', b1, b2, b3, b4, b5⟩

end Num

/-- The state of the series with the prefix `ps` at the end of the prefix. -/
theorem pre_state {ps : List ℕ} (ht : 0 < t) :
    rval (pre H ps) t = t ^ ps.length * Wt H (pre H ps) t ps.length ∧
      rder (pre H ps) t = t ^ ps.length *
        (Mt H (pre H ps) t ps.length + ps.length * Wt H (pre H ps) t ps.length) := by
  have ed : dig H (pre H ps) ps.length = fun _ => 0 := by
    funext j; simp only [dig]; rw [pre_of_lt (by omega), sub_self]
  have hp := pow_pos ht ps.length
  have hM : M (fun _ => 0) t = 0 := by simp [M, rval, rder]
  rw [Wt, Mt, ed, W_zero, hM]
  constructor
  · field_ring
  · field_ring

theorem starts_pre' (ps : List ℕ) : Starts (dig H (pre H ps) 0) ps := by
  rw [starts_iff]
  intro j hj
  simp only [dig, pre]
  rw [List.getD_eq_getElem _ _ hj]; ring

end

end Pronic.Gaps
