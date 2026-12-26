import Gaps.LandCheck

/-!
# Soundness of the check for new patterns

`Ok.land_sound`: if the computation succeeds for all patterns, then the digits of the double zeros obtained at
the last pattern of a tail contain a pattern again.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

namespace Num

variable {N : Num} {θ ε t : ℝ}

theorem isPre_iff {q r : List ℕ} : isPre q r = true ↔ q <+: r := by
  induction q generalizing r with
  | nil => simp [isPre]
  | cons a q ih =>
    cases r with
    | nil => simp [isPre]
    | cons b r => rw [isPre, Bool.and_eq_true, ih, List.cons_prefix_cons, Nat.beq_eq]

/-- A pattern at the end of the first `n` digits. -/
theorem patEnd_sound {pats rps : List (List ℕ)} (hr : rps = pats.map List.reverse) {lev : ℕ}
    {g : ℕ → ℤ} {rw : List ℕ} (hs : Starts g rw.reverse) (hp : patEnd rps lev rw.length rw = true) :
    ∃ k, lev ≤ k ∧ Pat pats g k := by
  rw [patEnd, List.any_eq_true] at hp
  obtain ⟨q', hq', h1⟩ := hp
  rw [Bool.and_eq_true, Nat.ble_eq, isPre_iff] at h1
  obtain ⟨h1, r, hr'⟩ := h1
  rw [hr, List.mem_map] at hq'
  obtain ⟨q, hq, rfl⟩ := hq'
  rw [List.length_reverse] at h1
  have h2 : rw.length = q.length + r.length := by rw [← hr']; simp
  refine ⟨rw.length + 1 - q.length, by omega, by omega, q, hq, ?_⟩
  have h3 : rw.reverse = r.reverse ++ q := by rw [← hr']; simp
  rw [h3, Starts.append] at hs
  have h4 : rw.length + 1 - q.length - 1 = r.reverse.length := by rw [List.length_reverse]; omega
  rw [h4]
  exact hs.2

theorem Ok.closes_sound (h : N.Ok θ ε t) {pats rps : List (List ℕ)} (hr : rps = pats.map List.reverse)
    {lev lim : ℕ} {g : ℕ → ℤ} (hg : Dig N.B g) (hT : Tl θ t g) {f : ℕ} :
    ∀ {n : ℕ} {rw : List ℕ} {X1 X2 : ℕ}, rw.length = n → Starts g rw.reverse →
      (X1 : ℝ) ≤ N.U * W (S g n) t → N.U * W (S g n) t ≤ X2 → N.closes rps lev lim f n rw X1 X2 = true →
      ∃ k, lev ≤ k ∧ Pat pats g k := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  induction f with
  | zero => intro n rw X1 X2 _ _ _ _ hc; simp [closes] at hc
  | succ f ih =>
    intro n rw X1 X2 hn hs h1 h2 hc
    rw [closes, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨-, hc⟩
    · rw [← hn] at hc
      exact patEnd_sound hr hs hc
    · obtain ⟨d, hdB, hgd⟩ := dig_toNat (hg.shift n) 0
      have h7 := allB_iff.1 hc d hdB
      have hgn := hg.shift n
      have hW := W_step hgn.bdd h.t0 h.tl
      have hd' : ((S g n 0 : ℤ) : ℝ) = d := by rw [hgd]; simp
      rw [hd', S_S] at hW
      have hW0 := W_nonneg (hg.shift (n + 1)) h.t0
      have e1 : N.U * W (S g n) t = t * (N.U * d + N.U * W (S g (n + 1)) t) := by rw [hW]; ring
      have a1 : ((N.b1 * X1 / N.U : ℕ) : ℝ) ≤ N.U * d + N.U * W (S g (n + 1)) t :=
        h.mul_b1 (by rw [← e1]; exact h1)
      have a2 : N.U * d + N.U * W (S g (n + 1)) t ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) :=
        h.mul_b2 (by positivity) (by rw [← e1]; exact h2)
      have hle : d * N.U ≤ N.b2 * X2 / N.U + 1 := by
        have : ((d * N.U : ℕ) : ℝ) ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) := by
          push_cast at a2 ⊢
          linarith [mul_nonneg hU.le hW0]
        exact_mod_cast this
      have a3 : ((N.b1 * X1 / N.U - d * N.U : ℕ) : ℝ) ≤ N.U * W (S g (n + 1)) t :=
        sub_le' (mul_nonneg hU.le hW0) (by push_cast at a1 ⊢; linarith)
      have hΘ := (mul_le_mul_of_nonneg_left (hT (n + 1) (by omega)) hU.le).trans h.hΘ
      rw [Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq] at h7
      rcases h7 with h7 | h7 | h7
      · exact absurd hle (not_le.2 h7)
      · exact absurd (by exact_mod_cast a3.trans hΘ) (not_le.2 h7)
      · refine ih (n := n + 1) (rw := d :: rw) (by simp [hn]) ?_ a3 ?_ h7
        · rw [List.reverse_cons, Starts.append]
          refine ⟨hs, ?_, trivial⟩
          rw [List.length_reverse, hn]; exact hgd
        · rw [mn_eq, Nat.cast_min]
          refine le_min ?_ hΘ
          rw [Nat.cast_sub hle]; push_cast at a2 ⊢; linarith

theorem Ok.goR_sound (h : N.Ok θ ε t) {k : St → Bool} {rx : List ℕ} : ∀ {g : ℕ → ℤ} {s : St} {j : ℕ},
    Dig N.B g → Tla θ t g → j = rx.length → Starts g rx.reverse → InSt N t (S g j) s → N.goR k rx s = true →
    ∃ s', InSt N t g s' ∧ k s' = true := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  induction rx with
  | nil =>
    intro g s j _ _ hj _ hs hk
    subst hj
    exact ⟨s, hs, hk⟩
  | cons d rx ih =>
    intro g s j hg hT hj hx hs hk
    subst hj
    rw [List.reverse_cons, Starts.append] at hx
    obtain ⟨hx1, hx2, -⟩ := hx
    rw [List.length_reverse] at hx2
    have hin : InSt N t (S g rx.length) (N.prep d s) :=
      h.prep_sound (hg.shift _) hx2 (by rw [S_S]; exact hs) (hT _)
    rw [goR, Bool.or_eq_true] at hk
    rcases hk with hk | hk
    · have h1 : (N.prep d s).y1 ≤ N.Θ := by
        exact_mod_cast hin.1.trans ((mul_le_mul_of_nonneg_left (hT _) hU.le).trans h.hΘ)
      rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq] at hk
      exact absurd h1 hk
    · exact ih hg hT rfl hx1 hin hk

/-- There is a new pattern for the tails that begin with `rx`: by a computation, or by cases. -/
inductive Land (N : Num) (rps : List (List ℕ)) (lev lim F d : ℕ) : List ℕ → Prop
  | leaf {rx : List ℕ} : N.landN rps lev lim F d rx = true → Land N rps lev lim F d rx
  | step {rx : List ℕ} : (∀ k < N.B + 1, Land N rps lev lim F d (k :: rx)) → Land N rps lev lim F d rx

theorem land_of_landT {rps : List (List ℕ)} {lev lim F d : ℕ} {exc : List (List ℕ)} {f : ℕ} :
    ∀ {rx : List ℕ}, N.landT rps lev lim F d exc f rx = true → (∀ e ∈ exc, Land N rps lev lim F d e) →
      Land N rps lev lim F d rx := by
  induction f with
  | zero =>
    intro rx h he
    rw [landT, Bool.or_eq_true] at h
    exact h.elim (fun h => he rx (mem_of_isIn h)) .leaf
  | succ f ih =>
    intro rx h he
    rw [landT, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact he rx (mem_of_isIn h)
    · exact .leaf h
    · exact .step fun k hk => ih (allB_iff.1 h k hk) he

/-- The check for new patterns succeeds for all patterns. -/
def LandPats (N : Num) (pats rps : List (List ℕ)) (lev lim F : ℕ) : Prop :=
  ∀ q ∈ pats, ∃ d u, q = d :: u ∧ Land N rps lev lim F d u.reverse

theorem landPats_of_all {pats rps : List (List ℕ)} {lev lim F f : ℕ}
    (h : N.landAll pats rps lev lim F f = true) : LandPats N pats rps lev lim F := fun q hq => by
  have h1 := List.all_eq_true.1 h q hq
  cases q with
  | nil => simp at h1
  | cons d u => exact ⟨d, u, rfl, land_of_landT h1 (by simp)⟩

theorem LandPats.append {A B rps : List (List ℕ)} {lev lim F : ℕ} (hA : LandPats N A rps lev lim F)
    (hB : LandPats N B rps lev lim F) : LandPats N (A ++ B) rps lev lim F :=
  fun q hq => (List.mem_append.1 hq).elim (hA q) (hB q)

/-- **Soundness of the check for new patterns.** -/
theorem Ok.land_sound (h : N.Ok θ ε t) {pats rps : List (List ℕ)} (hr : rps = pats.map List.reverse)
    {lev lim F : ℕ} (hc : LandPats N pats rps lev lim F) {g g' : ℕ → ℤ}
    (hg : Dig N.B g) (hT : Tl θ t g) (hg' : Dig N.B g') (hT' : Tl θ t g') {s : ℕ} (hs2 : 2 ≤ s)
    (hP : Pat pats g s) (hlast : ∀ k, s < k → ¬ Pat pats g k) {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ ε)
    (hW : W g' t = 1 + W (S g s) t - ω) : ∃ k, lev ≤ k ∧ Pat pats g' k := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  obtain ⟨hs1, q, hq, hq'⟩ := hP
  obtain ⟨d, u, rfl, h1⟩ := hc q hq
  · obtain ⟨hd, hu⟩ := Pat.split hs1 hq'
    have hTs := hT.shift (k := s) (by omega)
    have hω' := (mul_le_mul_of_nonneg_left hω hU.le).trans h.he
    -- one node
    have node : ∀ rx : List ℕ, Starts (S g s) rx.reverse → N.landN rps lev lim F d rx = true →
        ∃ k, lev ≤ k ∧ Pat pats g' k := by
      intro rx hx hn
      rw [landN, Bool.or_eq_true] at hn
      rcases hn with hn | hn
      · exfalso
        obtain ⟨k, hk1, hk2, q, hq, hk3⟩ := patEnd_sound hr hx hn
        refine hlast (s + k) (by omega) ⟨by omega, q, hq, ?_⟩
        rw [S_S] at hk3
        rwa [show s + k - 1 = s + (k - 1) by omega]
      · obtain ⟨st, hst, hk⟩ := h.goR_sound (hg.shift s) hTs rfl hx
          (h.st0_sound ((hg.shift s).shift _) (hTs.shift _)) hn
        rw [Bool.or_eq_true] at hk
        rcases hk with hk | hk
        · exfalso
          have h2 := h.prep_sound (hg.shift (s - 1)) (d := d) (by simpa [S] using hd)
            (by rw [S_S, show s - 1 + 1 = s by omega]; exact hst) (hT (s - 1) (by omega))
          have h3 : (N.prep d st).y1 ≤ N.Θ := by
            exact_mod_cast h2.1.trans ((mul_le_mul_of_nonneg_left (hT (s - 1) (by omega)) hU.le).trans h.hΘ)
          rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq] at hk
          exact hk h3
        · obtain ⟨h2, h3⟩ := add_bounds (N := N) (c := 1) hU (W_nonneg hg' h.t0) hω0 hω' hst.1 hst.2.1
            (by rw [hW]; push_cast; ring)
          rw [one_mul] at h2 h3
          exact h.closes_sound hr hg' hT' (n := 0) (rw := []) rfl (by simp [Starts]) (by simpa using h2) (by simpa using h3) hk
    -- the tree
    have all : ∀ rx : List ℕ, Land N rps lev lim F d rx → Starts (S g s) rx.reverse →
        ∃ k, lev ≤ k ∧ Pat pats g' k := by
      intro rx hl
      induction hl with
      | leaf hn => exact fun hx => node _ hx hn
      | @step rx _ ih =>
        intro hx
        obtain ⟨k, hkB, hk⟩ := dig_toNat (hg.shift s) rx.length
        refine ih k hkB ?_
        rw [List.reverse_cons, Starts.append]
        refine ⟨hx, ?_, trivial⟩
        rw [List.length_reverse]; simpa [S] using hk
    exact all u.reverse h1 (by rw [List.reverse_reverse]; exact hu)

end Num

end

end Pronic.Gaps
