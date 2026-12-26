import Gaps.SepCheck

/-!
# Soundness of the separation check

`Ok.sep_sound`: if the computation succeeds for all patterns, then at every pattern the double zeros obtained by
lowering the pattern digit by one are separated from all others.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

namespace Num

variable {N : Num} {p : Par} {θ ε t Δ₀ Lmin Lmax μ₁ μ₂ : ℝ}

/-- The conclusion of the separation check for a sequence `g`, a level `s` and the moment `m` of the new
digits. -/
def Sep (N : Num) (ε t Lmin Lmax μ₁ μ₂ : ℝ) (g : ℕ → ℤ) (s : ℕ) (m : ℝ) : Prop :=
  Lmin ≤ m - M (S g s) t ∧ m - M (S g s) t ≤ Lmax ∧
    ∀ (k : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω' e : ℝ), 1 ≤ k → 1 ≤ c → c ≤ g (k - 1) → ¬ (k = s ∧ c = 1) →
      Dig N.B b → 0 ≤ ω' → ω' ≤ ε → 0 ≤ e → e ≤ ε → W b t = c + W (S g k) t - ω' →
      ¬ ((1 - μ₁) * (t ^ s * (m - M (S g s) t)) ≤ t ^ k * (M b t - M (S g k) t - e) ∧
        t ^ k * (M b t - M (S g k) t - e) ≤ (1 + μ₂) * (t ^ s * (m - M (S g s) t)))

theorem Ok.leaf_sound (h : N.Ok θ ε t) (hp : N.ParOk p θ t Δ₀ Lmin Lmax μ₁ μ₂) (hμ1 : μ₁ ≤ 1) (hμ2 : -1 ≤ μ₂)
    {g : ℕ → ℤ} (hg : Dig N.B g) (hT : Tl θ t g)
    (hcost : ∀ (k : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω : ℝ), 1 ≤ k → 1 ≤ c → Dig N.B b → 0 ≤ ω →
      ω ≤ ε → W b t = c + W (S g k) t - ω → Δ₀ ≤ M b t - M (S g k) t)
    {s : ℕ} (hs2 : 2 ≤ s) {d : ℕ} (hd : g (s - 1) = d) {x : List ℕ} (hx : Starts (S g s) x) {st : St}
    (hst : InSt N t (S g s) st) {m1 m2 : ℕ} {m : ℝ} (hm1 : (m1 : ℝ) ≤ N.U * m) (hm2 : N.U * m ≤ m2)
    (hl : N.leaf p d x st m1 m2 = true) : Sep N ε t Lmin Lmax μ₁ μ₂ g s m := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  simp only [leaf, Bool.and_eq_true, Nat.ble_eq] at hl
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hl
  set Λ := m - M (S g s) t with hΛ
  have hL0 := hp.L0
  have hq : st.q2 ≤ m1 := by omega
  have hlow : ((m1 - st.q2 : ℕ) : ℝ) ≤ N.U * Λ := by
    rw [Nat.cast_sub hq, hΛ]
    have := hst.2.2.2
    linarith
  have hΛ0 : 0 < Λ := by
    have : (0 : ℝ) < ((m1 - st.q2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m1 - st.q2)
    exact (pos_iff_pos_of_mul_pos (this.trans_le hlow)).1 hU
  have hq' : st.q1 ≤ m2 := by
    have : (st.q1 : ℝ) ≤ m2 := by
      have h6 := hst.2.2.1
      have h7 := mul_pos hU hΛ0
      rw [hΛ, mul_sub] at h7
      linarith
    exact_mod_cast this
  have hupp : N.U * Λ ≤ ((m2 - st.q1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hq', hΛ]
    have := hst.2.2.1
    linarith
  -- the window
  set lo : ℕ := p.mlo * (m1 - st.q2) / N.U with hlo
  set hi : ℕ := p.mhi * (m2 - st.q1) / N.U + 1 with hhi
  have hlo' : (lo : ℝ) ≤ N.U * ((1 - μ₁) * Λ) := by
    refine div_le' h.U0 ?_
    have h6 := mul_le_mul hp.mlo hlow (Nat.cast_nonneg _) (mul_nonneg (by linarith) hU.le)
    rw [Nat.cast_mul]; linarith
  have hhi' : N.U * ((1 + μ₂) * Λ) ≤ hi := by
    refine le_div' h.U0 ?_
    have h6 := mul_le_mul hp.mhi hupp (mul_nonneg hU.le hΛ0.le) (Nat.cast_nonneg _)
    rw [Nat.cast_mul]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have h6 : (p.Lmin : ℝ) ≤ ((m1 - st.q2 : ℕ) : ℝ) := by exact_mod_cast h1
    exact le_of_mul_le_mul_left (hp.Lmin.trans (h6.trans hlow)) hU
  · have h6 : ((m2 - st.q1 : ℕ) : ℝ) ≤ (p.Lmax : ℝ) := by exact_mod_cast h2
    exact le_of_mul_le_mul_left (hupp.trans (h6.trans hp.Lmax)) hU
  intro k c b ω' e hk hc hcg hks hb hω0 hω he0 he hW hcon
  rw [← hΛ] at hcon
  rcases lt_trichotomy k s with hks' | hks' | hks'
  · -- an earlier digit
    have hin := h.prep_sound (hg.shift (s - 1)) (d := d) (by simpa [S] using hd)
      (by rw [S_S, show s - 1 + 1 = s by omega]; exact hst) (hT (s - 1) (by omega))
    have e1 : s - 1 - (s - 1 - k) = k := by omega
    have h6 := h.back_sound hp hg hT hcost (by omega : 1 ≤ s - 1) hin h5 (l₁ := t * ((1 - μ₁) * Λ))
      (l₂ := t * ((1 + μ₂) * Λ)) (by have := h.mul_t1 hlo'; linarith)
      (by have := h.mul_t2 (mul_nonneg hU.le (mul_nonneg (by linarith) hΛ0.le)) hhi'; linarith)
      (mul_nonneg h.t0.le (mul_nonneg (by linarith) hΛ0.le)) (s - 1 - k) c b ω' e (by omega) hc
      (by rw [e1]; exact hcg) hb hω0 hω he0 he (by rw [e1]; exact hW)
    rw [e1] at h6
    have e2 : t ^ s = t ^ k * (t ^ (s - 1 - k) * t) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have hpk := pow_pos h.t0 k
    refine h6 ⟨le_of_mul_le_mul_left ?_ hpk, le_of_mul_le_mul_left ?_ hpk⟩
    · have := hcon.1; rw [e2] at this; linarith
    · have := hcon.2; rw [e2] at this; linarith
  · -- the same digit
    subst hks'
    have hc2 : 2 ≤ c := by
      by_contra hn
      exact hks ⟨rfl, by omega⟩
    rw [hd] at hcg
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c = (c' + 2 : ℕ) := ⟨(c - 2).toNat, by omega⟩
    have h6 := allB_iff.1 h4 c' (by omega)
    have hω' := (mul_le_mul_of_nonneg_left hω hU.le).trans h.he
    obtain ⟨h7, h8⟩ := add_bounds (N := N) (c := c' + 2) hU (W_nonneg hb h.t0) hω0 hω' hst.1 hst.2.1
      (by rw [hW, hc']; push_cast; ring)
    have hpk := pow_pos h.t0 k
    have h9 : (1 - μ₁) * Λ ≤ M b t - M (S g k) t - e :=
      le_of_mul_le_mul_left (by linarith [hcon.1]) hpk
    have h10 : M b t - M (S g k) t - e ≤ (1 + μ₂) * Λ :=
      le_of_mul_le_mul_left (by linarith [hcon.2]) hpk
    refine h.not_dead p.F hb h6 ⟨h7, h8, ?_, ?_⟩
    · have h11 := mul_le_mul_of_nonneg_left h9 hU.le
      have h12 := hst.2.2.1
      have h13 := mul_nonneg hU.le he0
      push_cast; linarith
    · have h11 := mul_le_mul_of_nonneg_left h10 hU.le
      have h12 := hst.2.2.2
      have h13 := (mul_le_mul_of_nonneg_left he hU.le).trans h.he
      push_cast; linarith
  · -- a later digit
    obtain ⟨j, hj1, rfl⟩ : ∃ j, 1 ≤ j ∧ k = s + j := ⟨k - s, by omega, by omega⟩
    have h6 := h.later_sound hp (hg.shift s) (hT.shift (by omega)) hx h3 hlo' j c b ω' hj1 hc
      (by simpa [S, show j - 1 + s = s + j - 1 by omega] using hcg) hb hω0 hω (by rw [S_S]; exact hW)
    rw [S_S] at h6
    have hps := pow_pos h.t0 s
    have h7 := mul_lt_mul_of_pos_left h6 hps
    have h8 : 0 ≤ t ^ (s + j) * e := mul_nonneg (pow_nonneg h.t0.le _) he0
    have h9 := hcon.1
    rw [pow_add] at h8 h9
    linarith

theorem Ok.node_sound (h : N.Ok θ ε t) (hp : N.ParOk p θ t Δ₀ Lmin Lmax μ₁ μ₂) (hμ1 : μ₁ ≤ 1) (hμ2 : -1 ≤ μ₂)
    {g g' : ℕ → ℤ} (hg : Dig N.B g) (hT : Tl θ t g) (hg' : Dig N.B g') (hT' : Tl θ t g')
    (hcost : ∀ (k : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω : ℝ), 1 ≤ k → 1 ≤ c → Dig N.B b → 0 ≤ ω →
      ω ≤ ε → W b t = c + W (S g k) t - ω → Δ₀ ≤ M b t - M (S g k) t)
    {s : ℕ} (hs2 : 2 ≤ s) {d : ℕ} (hd : g (s - 1) = d) {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ ε)
    (hW : W g' t = 1 + W (S g s) t - ω) {x : List ℕ} (hx : Starts (S g s) x) {n : ℕ}
    (hb : N.brn (N.leaf p d x (N.enc x)) n (N.U + (N.enc x).y1 - N.e) (N.U + (N.enc x).y2) 0 0 N.U N.U = true) :
    Sep N ε t Lmin Lmax μ₁ μ₂ g s (M g' t) := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  have hst := h.enc_sound (hg.shift s) (hT.shift (by omega)) hx
  have hω' := (mul_le_mul_of_nonneg_left hω hU.le).trans h.he
  obtain ⟨h1, h2⟩ := add_bounds (N := N) (c := 1) hU (W_nonneg hg' h.t0) hω0 hω' hst.1 hst.2.1
    (by rw [hW]; push_cast; ring)
  rw [one_mul] at h1 h2
  obtain ⟨m1, m2, h3, h4, h5⟩ := h.brn_sound (A := 0) (φ := 1) hg' hT' h1 h2 (by simp) (by simp)
    zero_le_one (by simp) (by simp) hb
  rw [zero_add, one_mul] at h4 h5
  exact h.leaf_sound hp hμ1 hμ2 hg hT hcost hs2 hd hx hst h4 h5 h3

/-- The separation holds for the tails that begin with `x`: by a computation, or by cases. -/
inductive SepOk (N : Num) (p : Par) (d : ℕ) : List ℕ → Prop
  | leaf {x : List ℕ} : N.sepN p d x = true → SepOk N p d x
  | step {x : List ℕ} : (∀ k < N.B + 1, SepOk N p d (x ++ [k])) → SepOk N p d x

theorem sepOk_of_sepT {d : ℕ} {exc : List (List ℕ)} {f : ℕ} : ∀ {x : List ℕ}, N.sepT p d exc f x = true →
    (∀ e ∈ exc, SepOk N p d e) → SepOk N p d x := by
  induction f with
  | zero =>
    intro x h he
    rw [sepT, Bool.or_eq_true] at h
    exact h.elim (fun h => he x (mem_of_isIn h)) .leaf
  | succ f ih =>
    intro x h he
    rw [sepT, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact he x (mem_of_isIn h)
    · exact .leaf h
    · exact .step fun k hk => ih (allB_iff.1 h k hk) he

/-- The separation check succeeds for all patterns. -/
def SepPats (N : Num) (p : Par) (pats : List (List ℕ)) : Prop :=
  N.parOk p = true ∧ ∀ q ∈ pats, ∃ d u, q = d :: u ∧ SepOk N p d u

theorem sepPats_of_all {f : ℕ} {pats : List (List ℕ)} (h : N.sepAll p f pats = true) : SepPats N p pats := by
  rw [sepAll, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun q hq => ?_⟩
  have h1 := h.2 q hq
  cases q with
  | nil => simp at h1
  | cons d u => exact ⟨d, u, rfl, sepOk_of_sepT h1 (by simp)⟩

theorem SepPats.append {A B : List (List ℕ)} (hA : SepPats N p A) (hB : SepPats N p B) :
    SepPats N p (A ++ B) :=
  ⟨hA.1, fun q hq => (List.mem_append.1 hq).elim (hA.2 q) (hB.2 q)⟩

theorem Pat.split {g : ℕ → ℤ} {s : ℕ} {d : ℕ} {u : List ℕ} (hs : 1 ≤ s)
    (h : Starts (S g (s - 1)) (d :: u)) : g (s - 1) = d ∧ Starts (S g s) u := by
  obtain ⟨h1, h2⟩ := h
  rw [S_S, show s - 1 + 1 = s by omega] at h2
  exact ⟨by simpa [S] using h1, h2⟩

/-- **Soundness of the separation check.** -/
theorem Ok.sep_sound (h : N.Ok θ ε t) {pats : List (List ℕ)} (hc : SepPats N p pats)
    (h1 : (p.D0 : ℝ) ≤ N.U * Δ₀) (h2 : (p.mlo : ℝ) ≤ (1 - μ₁) * N.U) (h3 : (1 + μ₂) * N.U ≤ p.mhi)
    (h4 : N.U * Lmin ≤ p.Lmin) (h5 : (p.Lmax : ℝ) ≤ N.U * Lmax) (hμ1 : μ₁ ≤ 1) (hμ2 : -1 ≤ μ₂)
    {g g' : ℕ → ℤ} (hg : Dig N.B g) (hT : Tl θ t g) (hg' : Dig N.B g') (hT' : Tl θ t g')
    (hcost : ∀ (k : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω : ℝ), 1 ≤ k → 1 ≤ c → Dig N.B b → 0 ≤ ω →
      ω ≤ ε → W b t = c + W (S g k) t - ω → Δ₀ ≤ M b t - M (S g k) t)
    {s : ℕ} (hs2 : 2 ≤ s) (hP : Pat pats g s) {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ ε)
    (hW : W g' t = 1 + W (S g s) t - ω) : Sep N ε t Lmin Lmax μ₁ μ₂ g s (M g' t) := by
  obtain ⟨hs1, q, hq, hq'⟩ := hP
  obtain ⟨d, u, rfl, h6⟩ := hc.2 q hq
  obtain ⟨h7, h8⟩ := Pat.split hs1 hq'
  have hp := h.parOk hc.1 h1 h2 h3 h4 h5
  clear hq hq'
  induction h6 with
  | @leaf x h9 =>
    have hadm : N.adm (d :: x) = true := by
      refine h.adm_sound (hg.shift (s - 1)) (hT.shift (by omega)) ⟨by simpa [S] using h7, ?_⟩
      rw [S_S, show s - 1 + 1 = s by omega]; exact h8
    rw [sepN, hadm] at h9
    exact h.node_sound hp hμ1 hμ2 hg hT hg' hT' hcost hs2 h7 hω0 hω hW h8 (by simpa using h9)
  | @step x _ ih =>
    obtain ⟨k, hkB, hk⟩ := dig_toNat (hg.shift s) x.length
    exact ih k hkB (Starts.append.2 ⟨h8, by simpa [S] using hk, trivial⟩)

end Num

end

end Pronic.Gaps
