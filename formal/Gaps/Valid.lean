import Gaps.Check

/-!
# Validity of the fixed-point data, and enclosures from given digits

* `Num.ok_of_valid`: a finite computation (`Num.valid`) shows that the numbers of a record `Num` are valid
  bounds at every parameter of an interval.
* `Num.enc`: bounds for the weight and the moment of a tail that begins with given digits.
* `Num.adm`: a necessary condition for a word to occur in a tail.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

namespace Num

variable (N : Num)

/-- An upper bound for the constant of the lower envelope `J W ≤ M + c`. -/
def loC : ℕ → ℕ
  | 0 => 0
  | J + 1 => N.t2 * loC J / N.U + 1 + J * (N.B * N.t2)

/-- An upper bound for the constant of the upper envelope `M ≤ J W + c`. -/
def upC : ℕ → ℕ
  | 0 => N.Y
  | J + 1 => N.t2 * upC J / N.U + 1

/-- The numerical conditions on the data. -/
def valid : Bool :=
  Nat.blt 0 N.t1 && Nat.blt N.t2 N.U && Nat.ble (N.b1 * N.t2) (N.U * N.U) &&
  Nat.ble (N.U * N.U) (N.b2 * N.t1) &&
  Nat.ble (N.B * N.t2 * N.U * N.U) (N.Y * ((N.U - N.t2) * (N.U - N.t2))) &&
  Nat.ble (N.U * N.Θ) (N.Q * (N.U - N.t2)) &&
  N.Lo.all (fun p => Nat.ble (N.loC p.1) p.2) && N.Up.all (fun p => Nat.ble (N.upC p.1) p.2)

/-- Bounds for the weight and the moment. -/
structure St where
  y1 : ℕ
  y2 : ℕ
  q1 : ℕ
  q2 : ℕ

/-- The bounds after a digit is prepended. -/
def prep (d : ℕ) (s : St) : St :=
  ⟨N.t1 * (d * N.U + s.y1) / N.U, mn (N.t2 * (d * N.U + s.y2) / N.U + 1) N.Θ,
    N.t1 * (d * N.U + s.y1) / N.U + N.t1 * s.q1 / N.U,
    mn (N.t2 * (d * N.U + s.y2) / N.U + 1) N.Θ + (N.t2 * s.q2 / N.U + 1)⟩

/-- The bounds for a tail without any information on its digits. -/
def st0 : St := ⟨0, N.Θ, 0, N.Q⟩

/-- The bounds for a tail that begins with the digits `x`. -/
def enc : List ℕ → St
  | [] => N.st0
  | d :: x => N.prep d (enc x)

/-- The digits `x` can be the first digits of a tail. -/
def adm : List ℕ → Bool
  | [] => true
  | d :: x => Nat.ble (N.enc (d :: x)).y1 N.Θ && adm x

end Num

noncomputable section

/-- The sequence `g` begins with the digits `x`. -/
def Starts : (ℕ → ℤ) → List ℕ → Prop
  | _, [] => True
  | g, d :: x => g 0 = d ∧ Starts (S g 1) x

theorem starts_iff {g : ℕ → ℤ} {x : List ℕ} : Starts g x ↔ ∀ j (h : j < x.length), g j = x[j] := by
  induction x generalizing g with
  | nil => simp [Starts]
  | cons d x ih =>
    simp only [Starts, ih, List.length_cons]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      cases j with
      | zero => simpa using h1
      | succ j => simpa [S] using h2 j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      exact h (j + 1) (by omega)

theorem Starts.append {g : ℕ → ℤ} {x y : List ℕ} :
    Starts g (x ++ y) ↔ Starts g x ∧ Starts (S g x.length) y := by
  induction x generalizing g with
  | nil => simp [Starts]
  | cons d x ih =>
    simp only [List.cons_append, Starts, ih, List.length_cons, S_S, and_assoc]
    rw [Nat.add_comm 1]

/-- All remainders are at most `θ`. -/
def Tla (θ t : ℝ) (g : ℕ → ℤ) : Prop := ∀ k, W (S g k) t ≤ θ

theorem Tla.shift {θ t : ℝ} {g : ℕ → ℤ} (h : Tla θ t g) (k : ℕ) : Tla θ t (S g k) := fun j => by
  rw [S_S]; exact h _

theorem Tl.shift {θ t : ℝ} {g : ℕ → ℤ} (h : Tl θ t g) {k : ℕ} (hk : 1 ≤ k) : Tla θ t (S g k) := fun j => by
  rw [S_S]; exact h _ (by omega)

namespace Num

variable {N : Num} {θ ε t : ℝ} {g : ℕ → ℤ}

theorem lower_env {B : ℕ} {t u : ℝ} (h0 : 0 < t) (h1 : t < 1) (hu : t ≤ u) (J : ℕ) {c c' : ℝ}
    (hc : ∀ g, Dig B g → (J : ℝ) * W g t ≤ M g t + c) (hc' : t * c + J * (B * u) ≤ c') :
    ∀ g, Dig B g → ((J + 1 : ℕ) : ℝ) * W g t ≤ M g t + c' := fun g hg => by
  have h2 := hc _ (hg.shift 1)
  have h3 := W_step hg.bdd h0 h1
  have h4 := M_step hg.bdd h0 h1
  have h5 : ((g 0 : ℤ) : ℝ) ≤ B := by exact_mod_cast (hg 0).2
  have h6 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h7 : W g t ≤ t * W (S g 1) t + B * u := by
    rw [h3]
    have h8 : t * ((g 0 : ℤ) : ℝ) ≤ t * B := mul_le_mul_of_nonneg_left h5 h0.le
    have h9 : t * B ≤ u * B := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg B)
    linarith
  have h10 := mul_le_mul_of_nonneg_left h7 h6
  have h11 := mul_le_mul_of_nonneg_left h2 h0.le
  push_cast
  linarith

/-- **Validity.** -/
theorem ok_of_valid (h : N.valid = true) (ht1 : (N.t1 : ℝ) ≤ t * N.U) (ht2 : t * N.U ≤ N.t2)
    (hθ : N.U * θ ≤ N.Θ) (hε : N.U * ε ≤ N.e) : N.Ok θ ε t := by
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hU0 : 0 < N.U := by omega
  have hU : (0 : ℝ) < N.U := by exact_mod_cast hU0
  have h1' : (0 : ℝ) < N.t1 := by exact_mod_cast h1
  have h2' : (N.t2 : ℝ) < N.U := by exact_mod_cast h2
  have ht0 : 0 < t := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hU.le
    linarith
  have htl : t < 1 := by
    by_contra hn
    have := mul_le_mul_of_nonneg_right (not_lt.1 hn) hU.le
    linarith
  have h3' : (N.b1 : ℝ) * N.t2 ≤ N.U * N.U := by exact_mod_cast h3
  have h4' : (N.U : ℝ) * N.U ≤ N.b2 * N.t1 := by exact_mod_cast h4
  have hd : (0 : ℝ) < N.U - N.t2 := by linarith
  have hd1 : (N.U : ℝ) - N.t2 ≤ N.U * (1 - t) := by linarith
  have hY : ∀ g, Dig N.B g → N.U * M g t ≤ N.Y := fun g hg => by
    have h9 := M_le hg ht0 htl
    have h10 : ((N.B * N.t2 * N.U * N.U : ℕ) : ℝ) ≤ ((N.Y * ((N.U - N.t2) * (N.U - N.t2)) : ℕ) : ℝ) := by
      exact_mod_cast h5
    push_cast [Nat.cast_sub h2.le] at h10
    have h11 : XM N.B t / (1 - t) = (N.B * t) / ((1 - t) * (1 - t)) := by rw [XM, div_div]; norm_cast
    rw [h11] at h9
    refine (mul_le_mul_of_nonneg_left h9 hU.le).trans ?_
    have h12 : 0 < (1 - t) * (1 - t) := mul_pos (by linarith) (by linarith)
    rw [← mul_div_assoc, div_le_iff₀ h12]
    have h13 : (N.B : ℝ) * (t * N.U) * (N.U * N.U) ≤ N.B * N.t2 * (N.U * N.U) := by
      have := mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) N.B)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h14 : (N.Y : ℝ) * ((N.U - N.t2) * (N.U - N.t2)) ≤ N.Y * ((N.U * (1 - t)) * (N.U * (1 - t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd1 hd1 hd.le (hd.le.trans hd1)) (Nat.cast_nonneg _)
    have h15 : (N.U * N.U : ℝ) * (N.U * (N.B * t)) ≤ (N.U * N.U) * (N.Y * ((1 - t) * (1 - t))) := by
      linarith
    exact le_of_mul_le_mul_left h15 (by positivity)
  refine ⟨hU0, ht0, htl, ht1, ht2, ?_, ?_, ?_, ?_, hθ, ?_, hε, hY⟩
  · have h9 := mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) N.b1)
    have h10 : (N.U : ℝ) * (N.b1 * t) ≤ N.U * N.U := by linarith
    exact le_of_mul_le_mul_left h10 hU
  · have h9 := mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg (α := ℝ) N.b2)
    have h10 : (N.U : ℝ) * N.U ≤ N.U * (N.b2 * t) := by linarith
    exact le_of_mul_le_mul_left h10 hU
  · -- lower envelopes
    have key : ∀ J : ℕ, ∀ g, Dig N.B g → (J : ℝ) * W g t ≤ M g t + N.loC J / N.U := by
      intro J
      induction J with
      | zero => intro g hg; simpa [loC] using M_nonneg hg ht0
      | succ J ih =>
        refine lower_env ht0 htl (u := N.t2 / N.U) (by rwa [le_div_iff₀ hU]) J ih ?_
        have h9 : t * (N.loC J : ℝ) ≤ ((N.t2 * N.loC J / N.U + 1 : ℕ) : ℝ) := by
          refine le_div' hU0 ?_
          push_cast
          have := mul_le_mul_of_nonneg_right ht2 (Nat.cast_nonneg (α := ℝ) (N.loC J))
          linarith
        rw [loC, le_div_iff₀ hU]
        push_cast at h9 ⊢
        have h10 : (t * (N.loC J / N.U) + J * (N.B * (N.t2 / N.U))) * N.U
            = t * N.loC J + J * (N.B * N.t2) := by field_ring
        rw [h10]; linarith
    intro p hp g hg
    have h9 := key p.1 g hg
    have h10 : (N.loC p.1 : ℝ) ≤ p.2 := by exact_mod_cast h7 p hp
    have h11 := mul_le_mul_of_nonneg_left h9 hU.le
    have h12 : (N.U : ℝ) * (M g t + N.loC p.1 / N.U) = N.U * M g t + N.loC p.1 := by field_ring
    rw [h12] at h11
    linarith
  · -- upper envelopes
    have key : ∀ J : ℕ, ∀ g, Dig N.B g → N.U * M g t ≤ J * (N.U * W g t) + N.upC J := by
      intro J
      induction J with
      | zero => intro g hg; simpa [upC] using hY g hg
      | succ J ih =>
        intro g hg
        have h9 := ih _ (hg.shift 1)
        have h10 := W_step hg.bdd ht0 htl
        have h11 := M_step hg.bdd ht0 htl
        have h12 : t * W (S g 1) t ≤ W g t := by
          rw [h10]
          have : (0 : ℝ) ≤ g 0 := by exact_mod_cast (hg 0).1
          linarith [mul_nonneg ht0.le this]
        have h13 : t * (N.upC J : ℝ) ≤ ((N.t2 * N.upC J / N.U + 1 : ℕ) : ℝ) := by
          refine le_div' hU0 ?_
          push_cast
          have := mul_le_mul_of_nonneg_right ht2 (Nat.cast_nonneg (α := ℝ) (N.upC J))
          linarith
        have h14 := mul_le_mul_of_nonneg_left h9 ht0.le
        have h15 : (J : ℝ) * (N.U * (t * W (S g 1) t)) ≤ J * (N.U * W g t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 hU.le) (Nat.cast_nonneg J)
        rw [upC, h11]
        push_cast at h13 ⊢
        linarith
    intro p hp g hg
    have h9 := key p.1 g hg
    have h10 : (N.upC p.1 : ℝ) ≤ p.2 := by exact_mod_cast h8 p hp
    linarith
  · have h9 : ((N.U * N.Θ : ℕ) : ℝ) ≤ ((N.Q * (N.U - N.t2) : ℕ) : ℝ) := by exact_mod_cast h6
    push_cast [Nat.cast_sub h2.le] at h9
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have h10 : (N.U : ℝ) * (N.U * θ) ≤ N.U * N.Θ := mul_le_mul_of_nonneg_left hθ hU.le
    have h11 : (N.Q : ℝ) * (N.U - N.t2) ≤ N.Q * (N.U * (1 - t)) :=
      mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg _)
    have h12 : (N.U : ℝ) * (N.U * θ) ≤ N.U * (N.Q * (1 - t)) := by linarith
    exact le_of_mul_le_mul_left h12 hU

/-- The enclosure of a state. -/
def InSt (N : Num) (t : ℝ) (g : ℕ → ℤ) (s : St) : Prop := In N t g s.y1 s.y2 s.q1 s.q2

theorem Ok.prep_sound (h : N.Ok θ ε t) (hg : Dig N.B g) {d : ℕ} (hd : g 0 = d) {s : St}
    (hs : InSt N t (S g 1) s) (hθ : W g t ≤ θ) : InSt N t g (N.prep d s) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  have hW := W_step hg.bdd h.t0 h.tl
  have hM := M_step hg.bdd h.t0 h.tl
  have hd' : ((g 0 : ℤ) : ℝ) = d := by rw [hd]; simp
  rw [hd'] at hW
  have hW0 := W_nonneg (hg.shift 1) h.t0
  have hM0 := M_nonneg (hg.shift 1) h.t0
  have e1 : N.U * W g t = t * (N.U * d + N.U * W (S g 1) t) := by rw [hW]; ring
  have e2 : N.U * M g t = N.U * W g t + t * (N.U * M (S g 1) t) := by rw [hM]; ring
  have a1 : ((N.t1 * (d * N.U + s.y1) / N.U : ℕ) : ℝ) ≤ N.U * W g t := by
    rw [e1]; refine h.mul_t1 ?_; push_cast; linarith
  have a2 : N.U * W g t ≤ ((N.t2 * (d * N.U + s.y2) / N.U + 1 : ℕ) : ℝ) := by
    rw [e1]; refine h.mul_t2 (by positivity) ?_; push_cast; linarith
  have a3 : N.U * W g t ≤ ((mn (N.t2 * (d * N.U + s.y2) / N.U + 1) N.Θ : ℕ) : ℝ) := by
    rw [mn_eq, Nat.cast_min]
    exact le_min a2 ((mul_le_mul_of_nonneg_left hθ hU.le).trans h.hΘ)
  refine ⟨a1, a3, ?_, ?_⟩
  · simp only [prep]
    rw [e2, Nat.cast_add]
    exact add_le_add a1 (h.mul_t1 h3)
  · simp only [prep]
    rw [e2, Nat.cast_add]
    exact add_le_add a3 (h.mul_t2 (mul_nonneg hU.le hM0) h4)

theorem Ok.st0_sound (h : N.Ok θ ε t) (hg : Dig N.B g) (hT : Tla θ t g) : InSt N t g N.st0 := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  refine ⟨by simpa [st0] using mul_nonneg hU.le (W_nonneg hg h.t0), ?_,
    by simpa [st0] using mul_nonneg hU.le (M_nonneg hg h.t0), ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hT 0) hU.le).trans h.hΘ
  · exact (mul_le_mul_of_nonneg_left (M_le_of_tail hg (fun k => hT k) h.t0 h.tl) hU.le).trans h.hQ

theorem Ok.enc_sound (h : N.Ok θ ε t) {x : List ℕ} : ∀ {g : ℕ → ℤ}, Dig N.B g → Tla θ t g → Starts g x →
    InSt N t g (N.enc x) := by
  induction x with
  | nil => intro g hg hT _; exact h.st0_sound hg hT
  | cons d x ih =>
    intro g hg hT hs
    exact h.prep_sound hg hs.1 (ih (hg.shift 1) (hT.shift 1) hs.2) (by simpa using hT 0)

theorem Ok.adm_sound (h : N.Ok θ ε t) {x : List ℕ} : ∀ {g : ℕ → ℤ}, Dig N.B g → Tla θ t g → Starts g x →
    N.adm x = true := by
  induction x with
  | nil => intro g _ _ _; rfl
  | cons d x ih =>
    intro g hg hT hs
    have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
    have h1 := (h.enc_sound hg hT hs).1
    have h2 := (mul_le_mul_of_nonneg_left (hT 0) hU.le).trans h.hΘ
    rw [adm, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨by exact_mod_cast h1.trans h2, ih (hg.shift 1) (hT.shift 1) hs.2⟩

end Num

end

end Pronic.Gaps
