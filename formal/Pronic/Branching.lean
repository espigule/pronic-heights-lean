import Mathlib.Data.List.GetD
import Pronic.ExplicitAnchors
import Pronic.SquareAnchors

/-!
# Infinitely many components at the heights 9 and 25

At these heights no explicit reference is known. As in Proposition 6.9 of the paper, the tree of
initial blocks is localized at a fixed prefix, and a finite table shows that every marked prefix is
followed by a marked prefix at most three digits later. The table is checked by a program on
rational numbers that Lean evaluates (`chain`, `covers`).
-/

open Filter Topology Set
open Pronic.Live (child V X tail Pinf)

namespace Pronic.Cascade

noncomputable section

/-! ### Maxima over a small interval -/

/-- `Y` attains its maximum over `[b₁, b₂]` at `b`. -/
def MaxK (b₁ b₂ : ℝ) (Y : ℝ → ℝ) (b : ℝ) : Prop := b ∈ Icc b₁ b₂ ∧ ∀ c ∈ Icc b₁ b₂, Y c ≤ Y b

theorem exists_maxK {b₁ b₂ : ℝ} (h : b₁ ≤ b₂) {Y : ℝ → ℝ} (hY : ContinuousOn Y (Icc b₁ b₂)) :
    ∃ b, MaxK b₁ b₂ Y b := by
  obtain ⟨b, h1, h2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h) hY
  exact ⟨b, h1, fun c hc => h2 hc⟩

theorem child_cont {b₁ b₂ : ℝ} {Y : ℝ → ℝ} (hY : ContinuousOn Y (Icc b₁ b₂)) (g : ℤ) :
    ContinuousOn (child Y g) (Icc b₁ b₂) := continuousOn_id.mul (hY.sub continuousOn_const)

theorem child_max {b₁ b₂ : ℝ} (h1 : 0 < b₁) {Y : ℝ → ℝ} {b b' : ℝ} {g : ℤ} (hb : MaxK b₁ b₂ Y b)
    (hg : 0 < Y b - g) (hb' : MaxK b₁ b₂ (child Y g) b') :
    b₁ * (Y b - g) ≤ child Y g b' ∧ child Y g b' ≤ b₂ * (Y b - g) := by
  constructor
  · calc b₁ * (Y b - g) ≤ b * (Y b - g) := by gcongr; exact hb.1.1
      _ ≤ child Y g b' := hb'.2 b hb.1
  · have h2 : Y b' - g ≤ Y b - g := by linarith [hb.2 b' hb'.1]
    have h3 : 0 < b' := lt_of_lt_of_le h1 hb'.1.1
    calc child Y g b' = b' * (Y b' - g) := rfl
      _ ≤ b' * (Y b - g) := by gcongr
      _ ≤ b₂ * (Y b - g) := by gcongr; exact hb'.1.2

theorem child_shift {b₁ b₂ : ℝ} {Y : ℝ → ℝ} {b b' : ℝ} {g : ℤ} (hb : MaxK b₁ b₂ (child Y g) b)
    (hb' : MaxK b₁ b₂ (child Y (g - 1)) b') :
    child Y g b + b₁ ≤ child Y (g - 1) b' ∧ child Y (g - 1) b' ≤ child Y g b + b₂ := by
  have e : ∀ c, child Y (g - 1) c = child Y g c + c := fun c => by
    simp only [child]; push_cast; ring
  constructor
  · have := hb'.2 b hb.1
    rw [e b] at this
    linarith [hb.1.1]
  · have := hb.2 b' hb'.1
    rw [e b']
    linarith [hb'.1.2]

/-! ### Tables -/

/-- The rational parameters of a table: the interval, `lim ≤ W/(b₂ - 1)`, the window `[ε, lam]`. -/
structure Params where
  (b₁ b₂ lim eps lam : ℚ)
  W : ℤ

/-- A row: if the maximum of the continuation `σN` lies in `[u, v]`, follow `σN` (or `σ(N-1)` if
`other`), then the offsets `w`; the last maximum has integer part `last`. -/
structure Row where
  (u v : ℚ)
  other : Bool
  w : List ℤ
  last : ℤ

/-- Interval arithmetic along the offsets `w`. -/
def chain (p : Params) (last : ℤ) : List ℤ → ℚ → ℚ → Bool
  | [], lo, hi => decide (1 ≤ last ∧ last ≤ p.W ∧ last + p.eps ≤ lo ∧ hi ≤ last + p.lam)
  | g :: w, lo, hi => decide (0 ≤ g ∧ g ≤ p.W ∧ (g : ℚ) < lo ∧ hi - g ≤ p.lim) &&
      chain p last w (p.b₁ * (lo - g)) (p.b₂ * (hi - g))

def rowOK (p : Params) (r : Row) : Bool :=
  let lo := max r.u (p.b₁ * p.eps)
  let hi := min r.v (p.b₂ * p.lam)
  if r.other then chain p r.last r.w (lo + p.b₁) (hi + p.b₂) else chain p r.last r.w lo hi

def covers : ℚ → List Row → ℚ → Bool
  | left, [], right => decide (right < left)
  | left, r :: rs, right => decide (r.u ≤ left) && covers r.v rs right

def Params.K (p : Params) : Set ℝ := Icc (p.b₁ : ℝ) p.b₂

/-- `max Y = N + f` with `1 ≤ N ≤ W` and `ε ≤ f ≤ lam`, attained at `b`. -/
def MarkedAt (p : Params) (Y : ℝ → ℝ) (b : ℝ) (N : ℤ) : Prop :=
  MaxK p.b₁ p.b₂ Y b ∧ 1 ≤ N ∧ N ≤ p.W ∧ (p.eps : ℝ) ≤ Y b - N ∧ Y b - N ≤ p.lam

/-- The offsets `w` can be appended to `Y`, and the result is marked. -/
def Valid (p : Params) : List ℤ → (ℝ → ℝ) → Prop
  | [], Y => ∃ b N, MarkedAt p Y b N
  | g :: w, Y => 0 ≤ g ∧ g ≤ p.W ∧ (∃ b, MaxK p.b₁ p.b₂ Y b ∧ Y b - g ≤ p.lim) ∧ Valid p w (child Y g)

theorem chain_valid {p : Params} (h1 : 0 < p.b₁) (h2 : p.b₁ ≤ p.b₂) {last : ℤ} (w : List ℤ) :
    ∀ {lo hi : ℚ} {Y : ℝ → ℝ} {b : ℝ}, chain p last w lo hi = true → ContinuousOn Y p.K →
      MaxK p.b₁ p.b₂ Y b → (lo : ℝ) ≤ Y b → Y b ≤ hi → Valid p w Y := by
  have h1' : (0 : ℝ) < p.b₁ := by exact_mod_cast h1
  have h2' : (p.b₁ : ℝ) ≤ p.b₂ := by exact_mod_cast h2
  induction w with
  | nil =>
    intro lo hi Y b hc _ hb hlo hhi
    simp only [chain, decide_eq_true_eq] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have c3' : ((last : ℤ) : ℝ) + p.eps ≤ lo := by exact_mod_cast c3
    have c4' : (hi : ℝ) ≤ last + p.lam := by exact_mod_cast c4
    exact ⟨b, last, hb, c1, c2, by linarith, by linarith⟩
  | cons g w ih =>
    intro lo hi Y b hc hY hb hlo hhi
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨c1, c2, c3, c4⟩, c5⟩ := hc
    have c3' : ((g : ℤ) : ℝ) < lo := by exact_mod_cast c3
    have c4' : (hi : ℝ) - g ≤ p.lim := by exact_mod_cast c4
    have hY' := child_cont hY g
    obtain ⟨b', hb'⟩ := exists_maxK h2' hY'
    obtain ⟨d1, d2⟩ := child_max h1' hb (by linarith) hb'
    refine ⟨c1, c2, ⟨b, hb, by linarith⟩, ih c5 hY' hb' ?_ ?_⟩
    · push_cast
      refine le_trans ?_ d1
      gcongr
    · push_cast
      refine d2.trans ?_
      have : (0 : ℝ) ≤ p.b₂ := by linarith
      gcongr

theorem covers_spec (rows : List Row) : ∀ {left right : ℚ}, covers left rows right = true →
    ∀ x : ℝ, (left : ℝ) ≤ x → x ≤ right → ∃ r ∈ rows, (r.u : ℝ) ≤ x ∧ x ≤ r.v := by
  induction rows with
  | nil =>
    intro left right hc x h1 h2
    simp only [covers, decide_eq_true_eq] at hc
    have : (right : ℝ) < left := by exact_mod_cast hc
    linarith
  | cons r rs ih =>
    intro left right hc x h1 h2
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    have h3 : (r.u : ℝ) ≤ left := by exact_mod_cast hc.1
    rcases le_or_gt x r.v with h4 | h4
    · exact ⟨r, List.mem_cons_self, by linarith, h4⟩
    · obtain ⟨r', h5, h6⟩ := ih hc.2 x h4.le h2
      exact ⟨r', List.mem_cons_of_mem _ h5, h6⟩

/-- A complete table for the parameters `p`. -/
structure Table (p : Params) (rows : List Row) : Prop where
  b1 : 1 < p.b₁
  b12 : p.b₁ < p.b₂
  eps0 : 0 < p.eps
  lam1 : 1 + p.lam < p.lim
  lim : p.lim * (p.b₂ - 1) ≤ p.W
  rows_ok : rows.all (rowOK p) = true
  cover : covers (p.b₁ * p.eps) rows (p.b₂ * p.lam) = true

/-- A marked prefix is followed by a marked prefix. -/
theorem Table.step {p : Params} {rows : List Row} (T : Table p rows) {Y : ℝ → ℝ}
    (hY : ContinuousOn Y p.K) {b : ℝ} {N : ℤ} (hm : MarkedAt p Y b N) :
    ∃ g w, (g = N ∨ g = N - 1) ∧ Valid p (g :: w) Y := by
  obtain ⟨hb, hN1, hN2, hf1, hf2⟩ := hm
  have h1 : (1 : ℝ) < p.b₁ := by exact_mod_cast T.b1
  have h2 : (p.b₁ : ℝ) < p.b₂ := by exact_mod_cast T.b12
  have h3 : (0 : ℝ) < p.eps := by exact_mod_cast T.eps0
  have h4 : 1 + (p.lam : ℝ) < p.lim := by exact_mod_cast T.lam1
  have hYA := child_cont hY N
  obtain ⟨a, ha⟩ := exists_maxK h2.le hYA
  obtain ⟨d1, d2⟩ := child_max (by linarith) hb (by linarith) ha
  have d1' : ((p.b₁ * p.eps : ℚ) : ℝ) ≤ child Y N a := by
    push_cast
    refine le_trans ?_ d1
    gcongr
  have d2' : child Y N a ≤ ((p.b₂ * p.lam : ℚ) : ℝ) := by
    push_cast
    refine d2.trans ?_
    have : (0 : ℝ) ≤ p.b₂ := by linarith
    gcongr
  obtain ⟨r, hr, hu, hv⟩ := covers_spec rows T.cover _ d1' d2'
  have hrow := List.all_eq_true.1 T.rows_ok r hr
  have hlo : ((max r.u (p.b₁ * p.eps) : ℚ) : ℝ) ≤ child Y N a := by
    push_cast at d1' ⊢
    exact max_le hu d1'
  have hhi : child Y N a ≤ ((min r.v (p.b₂ * p.lam) : ℚ) : ℝ) := by
    push_cast at d2' ⊢
    exact le_min hv d2'
  have b10 : (0 : ℚ) < p.b₁ := lt_trans one_pos T.b1
  simp only [rowOK] at hrow
  split_ifs at hrow with ho
  · -- follow `N - 1`
    have hYB := child_cont hY (N - 1)
    obtain ⟨a', ha'⟩ := exists_maxK h2.le hYB
    obtain ⟨e1, e2⟩ := child_shift ha ha'
    refine ⟨N - 1, r.w, Or.inr rfl, by omega, by omega, ⟨b, hb, ?_⟩,
      chain_valid b10 T.b12.le r.w hrow hYB ha' ?_ ?_⟩
    · push_cast; linarith
    · push_cast at hlo ⊢; linarith
    · push_cast at hhi ⊢; linarith
  · exact ⟨N, r.w, Or.inl rfl, by omega, hN2, ⟨b, hb, by linarith⟩,
      chain_valid b10 T.b12.le r.w hrow hYA ha hlo hhi⟩

/-- The infinite path through the tree given by a table. -/
theorem Table.path {p : Params} {rows : List Row} (T : Table p rows) {Y₀ : ℝ → ℝ}
    (hY₀ : ContinuousOn Y₀ p.K) {b₀ : ℝ} {N₀ : ℤ} (hm₀ : MarkedAt p Y₀ b₀ N₀) :
    ∃ (g : ℕ → ℤ) (Y : ℕ → ℝ → ℝ), Y 0 = Y₀ ∧ (∀ n, Y (n + 1) = child (Y n) (g n)) ∧
      (∀ n, 0 ≤ g n ∧ g n ≤ p.W) ∧ (∀ n, ∃ b, MaxK p.b₁ p.b₂ (Y n) b ∧ Y n b - g n ≤ p.lim) ∧
      ∀ n, ∃ k, n ≤ k ∧ ∃ b N, MarkedAt p (Y k) b N ∧ (g k = N ∨ g k = N - 1) := by
  classical
  let S := {s : (ℝ → ℝ) × List ℤ // ContinuousOn s.1 p.K ∧ Valid p s.2 s.1}
  have hstep : ∀ s : S, ∃ (g : ℤ) (s' : S), s'.1.1 = child s.1.1 g ∧ (0 ≤ g ∧ g ≤ p.W) ∧
      (∃ b, MaxK p.b₁ p.b₂ s.1.1 b ∧ s.1.1 b - g ≤ p.lim) ∧
      (s.1.2 = [] → ∃ b N, MarkedAt p s.1.1 b N ∧ (g = N ∨ g = N - 1)) ∧
      (s.1.2 ≠ [] → s'.1.2.length < s.1.2.length) := by
    rintro ⟨⟨Y, w⟩, hY, hv⟩
    match w, hv with
    | [], hv =>
      obtain ⟨b, N, hm⟩ := hv
      obtain ⟨g, w', hg, h0, h1, h2, h3⟩ := T.step hY hm
      exact ⟨g, ⟨(child Y g, w'), child_cont hY g, h3⟩, rfl, ⟨h0, h1⟩, h2, fun _ => ⟨b, N, hm, hg⟩,
        fun h => absurd rfl h⟩
    | g :: w', hv =>
      obtain ⟨h0, h1, h2, h3⟩ := hv
      exact ⟨g, ⟨(child Y g, w'), child_cont hY g, h3⟩, rfl, ⟨h0, h1⟩, h2, fun h => by simp at h,
        fun _ => by simp⟩
  choose G next hG1 hG2 hG3 hG4 hG5 using hstep
  let s₀ : S := ⟨(Y₀, []), hY₀, b₀, N₀, hm₀⟩
  let sq : ℕ → S := fun n => next^[n] s₀
  have hsq : ∀ n, sq (n + 1) = next (sq n) := fun n => Function.iterate_succ_apply' next n s₀
  refine ⟨fun n => G (sq n), fun n => (sq n).1.1, rfl, fun n => ?_, fun n => hG2 _, fun n => hG3 _, ?_⟩
  · show (sq (n + 1)).1.1 = child (sq n).1.1 (G (sq n))
    rw [hsq n]; exact hG1 _
  · -- the word of the state gets shorter until it is empty
    have key : ∀ l n, (sq n).1.2.length ≤ l → ∃ k, n ≤ k ∧ (sq k).1.2 = [] := by
      intro l
      induction l with
      | zero => exact fun n hn => ⟨n, le_rfl, List.length_eq_zero_iff.1 (by omega)⟩
      | succ l ih =>
        intro n hn
        by_cases h : (sq n).1.2 = []
        · exact ⟨n, le_rfl, h⟩
        · have := hG5 (sq n) h
          rw [← hsq n] at this
          obtain ⟨k, hk, hk'⟩ := ih (n + 1) (by omega)
          exact ⟨k, by omega, hk'⟩
    intro n
    obtain ⟨k, hk, hk'⟩ := key _ n le_rfl
    exact ⟨k, hk, hG4 (sq k) hk'⟩

/-! ### A lower bound near a double zero -/

/-- Real divided differences of `xⁿ` at `t, t` and at `s, t, t`. -/
def rdd (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => t * rdd t n + t ^ n

def rsd (s t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => s * rsd s t n + rdd t n

theorem rdd_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ rdd t n := by
  induction n with
  | zero => simp [rdd]
  | succ n ih => simp only [rdd]; positivity

theorem rsd_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ rsd s t n := by
  induction n with
  | zero => simp [rsd]
  | succ n ih =>
    have := rdd_nonneg ht n
    simp only [rsd]; positivity

theorem dd_ofReal (t : ℝ) (n : ℕ) : dd t n = (rdd t n : ℂ) := by
  induction n with
  | zero => simp [dd, rdd]
  | succ n ih => simp only [dd, rdd, ih, Complex.conj_ofReal]; push_cast; ring

theorem sd_ofReal (s t : ℝ) (n : ℕ) : sd s t n = (rsd s t n : ℂ) := by
  induction n with
  | zero => simp [sd, rsd]
  | succ n ih => simp only [sd, rsd, ih, dd_ofReal]; push_cast; ring

/-- A series with nonnegative coefficients from degree two on, the second at least one, is at least
`(s - t)²` if it has a double zero at `t`. -/
theorem sq_le_rval {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) (h2 : 1 ≤ c 2) (hpos : ∀ n, 2 ≤ n → 0 ≤ c n)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (hz : rval c t = 0)
    (hd : rder c t = 0) : (s - t) ^ 2 ≤ rval c s := by
  have ns : ‖(s : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have nt : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hQ := (Q_ofReal ht0.ne').2 ⟨hz, hd⟩
  have e := val_taylor hc ns nt
  rw [hQ.1, hQ.2, mul_zero, zero_add, zero_add, Complex.conj_ofReal] at e
  have hsum := summable_sval hc ns nt
  have e2 : sval c s t = ((∑' n, (c n : ℝ) * rsd s t n : ℝ) : ℂ) := by
    unfold sval
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => by rw [sd_ofReal]; push_cast; ring
  have hsum' : Summable fun n => (c n : ℝ) * rsd s t n := by
    refine Complex.summable_ofReal.1 (hsum.congr fun n => ?_)
    rw [sd_ofReal]; push_cast; ring
  have h3 : 1 ≤ ∑' n, (c n : ℝ) * rsd s t n := by
    have h4 : (c 2 : ℝ) * rsd s t 2 ≤ ∑' n, (c n : ℝ) * rsd s t n := by
      refine hsum'.le_tsum 2 fun n _ => ?_
      match n with
      | 0 => simp [rsd]
      | 1 => simp [rsd, rdd]
      | n + 2 =>
        have h5 : (0 : ℝ) ≤ c (n + 2) := by exact_mod_cast hpos (n + 2) (by omega)
        exact mul_nonneg h5 (rsd_nonneg hs0.le ht0.le _)
    have h5 : rsd s t 2 = 1 := by simp [rsd, rdd]
    have h6 : (1 : ℝ) ≤ c 2 := by exact_mod_cast h2
    rw [h5, mul_one] at h4
    linarith
  rw [rval_eq_re, e, e2]
  have e3 : ((s : ℂ) - t) * (s - t) * ((∑' n, (c n : ℝ) * rsd s t n : ℝ) : ℂ) =
      (((s - t) ^ 2 * ∑' n, (c n : ℝ) * rsd s t n : ℝ) : ℂ) := by push_cast; ring
  rw [e3, Complex.ofReal_re]
  nlinarith [sq_nonneg (s - t)]

/-! ### From a path to a live reference -/

theorem X_congr {q m : ℝ} {g g' : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, g i = g' i) : X q m g n = X q m g' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show child (X q m g n) (g n) = child (X q m g' n) (g' n)
    rw [ih fun i hi => h i (by omega), h n (by omega)]

/-- What a table at a height next to `q²` has to provide, besides its finite checks: the prefix
`pre` (offsets) is marked, and it is negative at both ends of the interval. -/
structure Start (p : Params) (q : ℕ) (m : ℤ) (pre : List ℤ) : Prop where
  W : p.W = 2 * q - 2
  digits : ∀ i < pre.length, 0 ≤ pre.getD i 0 ∧ pre.getD i 0 ≤ p.W
  left : X q m (fun i => pre.getD i 0) pre.length p.b₁ < 0
  right : X q m (fun i => pre.getD i 0) pre.length p.b₂ < 0
  marked : ∃ b N, MarkedAt p (X q m (fun i => pre.getD i 0) pre.length) b N

/-- `β U_σ(β)` in terms of the limit and of the tail sum, at every `β > 1`. -/
theorem X_eq {q m W : ℝ} {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {b : ℝ} (hb : 1 < b)
    (n : ℕ) : X q m g n b = b ^ n * Pinf q m g b + g n + tail g b⁻¹ n := by
  obtain ⟨hr0, hr1⟩ := Live.inv_lt_one' hb
  have hb0 : b ≠ 0 := by linarith
  have hsum := Live.summable_offsets hg hr0 hr1
  have h1 := hsum.sum_add_tsum_nat_add n
  have h3 : ∑' i, (g (i + n) : ℝ) * b⁻¹ ^ (i + n) = b⁻¹ ^ n * ∑' i, (g (i + n) : ℝ) * b⁻¹ ^ i := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by rw [pow_add]; ring
  have hpow : b ^ n * b⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb0, one_pow]
  have hsn : Summable fun i => (g (i + n) : ℝ) * b⁻¹ ^ i :=
    Live.summable_offsets (g := fun i => g (i + n)) (fun i => hg _) hr0 hr1
  have h4 : ∑' i, (g (i + n) : ℝ) * b⁻¹ ^ i = g n + tail g b⁻¹ n := by
    rw [hsn.tsum_eq_zero_add]
    simp only [zero_add, pow_zero, mul_one, tail]
    congr 1
    exact tsum_congr fun i => by rw [show i + 1 + n = n + 1 + i by ring]
  rw [Live.X_closed hb0]
  unfold Pinf
  rw [← h1, h3, h4]
  linear_combination ((g n : ℝ) + tail g b⁻¹ n) * hpow

theorem summable_tail {W : ℝ} {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) : Summable fun i => (g (n + 1 + i) : ℝ) * r ^ (i + 1) := by
  refine ((Live.summable_offsets (g := fun i => g (n + 1 + i)) (fun i => hg _) hr0 hr1).mul_left r).congr
    fun i => ?_
  ring

theorem hasSum_geom_succ (W : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun i : ℕ => W * r ^ (i + 1)) (W * r / (1 - r)) := by
  have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (W * r)
  rw [← div_eq_mul_inv] at this
  exact this.congr_fun (fun i => by ring) |> fun h => h

theorem tail_le {W : ℝ} {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) : tail g r n ≤ W * r / (1 - r) :=
  hasSum_le (fun i => mul_le_mul_of_nonneg_right (hg _).2 (by positivity))
    (summable_tail hg hr0 hr1 n).hasSum (hasSum_geom_succ W hr0 hr1)

/-- The tail sums depend on the base in a Lipschitz way, uniformly in the offsets. -/
theorem tail_lip {W : ℝ} {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {r r' ρ : ℝ}
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (h1 : r ≤ ρ) (h2 : r' ≤ ρ) (hρ : ρ < 1) (n : ℕ) :
    tail g r n - tail g r' n ≤ W * |r - r'| / (1 - ρ) ^ 2 := by
  have hW : 0 ≤ W := (hg 0).1.trans (hg 0).2
  have hd : 0 < 1 - ρ := by linarith
  have s1 := summable_tail hg hr (by linarith) n
  have s2 := summable_tail hg hr' (by linarith) n
  rcases le_total r r' with h | h
  · have : tail g r n ≤ tail g r' n := by
      refine s1.tsum_le_tsum (fun i => ?_) s2
      have := (hg (n + 1 + i)).1
      gcongr
    have h3 : 0 ≤ W * |r - r'| / (1 - ρ) ^ 2 := by positivity
    linarith
  · have h3 : tail g r n - tail g r' n ≤ W * r / (1 - r) - W * r' / (1 - r') := by
      refine hasSum_le (fun i => ?_) (s1.hasSum.sub s2.hasSum)
        ((hasSum_geom_succ W hr (by linarith)).sub (hasSum_geom_succ W hr' (by linarith)))
      have h4 : r' ^ (i + 1) ≤ r ^ (i + 1) := by gcongr
      have h5 := mul_le_mul_of_nonneg_right (hg (n + 1 + i)).2 (sub_nonneg.2 h4)
      linarith
    refine h3.trans ?_
    have h4 : 0 < 1 - r := by linarith
    have h5 : 0 < 1 - r' := by linarith
    have e : W * r / (1 - r) - W * r' / (1 - r') = W * (r - r') / ((1 - r) * (1 - r')) := by
      field_simp
      ring
    rw [e, abs_of_nonneg (by linarith)]
    have h6 : (1 - ρ) ^ 2 ≤ (1 - r) * (1 - r') := by nlinarith
    have h7 : 0 ≤ r - r' := by linarith
    gcongr

set_option maxHeartbeats 1600000 in
/-- **A table gives infinitely many components.** -/
theorem branch_anchor {p : Params} {rows : List Row} (T : Table p rows) {q k : ℕ} {pre : List ℤ}
    (hq : 3 ≤ q) (hk : k ≤ 2) (S : Start p q ((q : ℤ) ^ 2 - 2 * q + k) pre) (hql : (q : ℚ) ≤ p.b₁)
    (hqr : p.b₂ ≤ (q : ℚ) + 1)
    (I1 : (2 * (q : ℚ) - 2) * p.b₁⁻¹ / (1 - p.b₁⁻¹) < 2)
    (I2 : (2 * (q : ℚ) - 2) * p.b₁⁻¹ ^ 2 / (1 - p.b₁⁻¹) ^ 2 < 1)
    (I3 : 0 < 2 - (2 * (q : ℚ) - 2) * p.b₁⁻¹ - 2 * ((q : ℚ) ^ 2 - 2 + k) * p.b₁⁻¹ ^ 3 / (1 - p.b₁⁻¹) ^ 2) :
    PartsBetween (q ^ 2 - 2 + k) q := by
  -- the rational data as real numbers
  have b1 : (1 : ℝ) < p.b₁ := by exact_mod_cast T.b1
  have b12 : (p.b₁ : ℝ) < p.b₂ := by exact_mod_cast T.b12
  have he : (0 : ℝ) < p.eps := by exact_mod_cast T.eps0
  have hlam : 1 + (p.lam : ℝ) < p.lim := by exact_mod_cast T.lam1
  have hlim : (p.lim : ℝ) * (p.b₂ - 1) ≤ p.W := by exact_mod_cast T.lim
  have hqz : (3 : ℤ) ≤ q := by exact_mod_cast hq
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hkz0 : (0 : ℤ) ≤ k := by positivity
  have hkz : (k : ℤ) ≤ 2 := by exact_mod_cast hk
  have hWz := S.W
  have hW0 : (0 : ℝ) ≤ p.W := by rw [hWz]; push_cast; linarith
  have hlim0 : (0 : ℝ) ≤ p.lim := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨b, N, -, -, -, h1, h2⟩ := S.marked
    linarith
  set m : ℤ := (q : ℤ) ^ 2 - 2 * q + k with hm
  set L := pre.length with hL
  set P0 : ℕ → ℤ := fun i => pre.getD i 0 with hP0
  have hP0W : ∀ n, (0 : ℝ) ≤ P0 n ∧ (P0 n : ℝ) ≤ p.W := fun n => by
    by_cases h : n < L
    · have := S.digits n h
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    · have : P0 n = 0 := by simp only [hP0]; exact List.getD_eq_default _ _ (not_lt.1 h)
      rw [this]; simpa using hW0
  have hKsub : p.K ⊆ Ioi 1 := fun x hx => lt_of_lt_of_le b1 hx.1
  have hY₀ : ContinuousOn (X q m P0 L) p.K := ((Live.X_reach (W := p.W) hP0W L).continuousOn).mono hKsub
  obtain ⟨b₀, N₀, hm₀⟩ := S.marked
  obtain ⟨g, Y, hY0, hYs, hgW, hgl, hinf⟩ := T.path hY₀ hm₀
  -- the full sequence of offsets
  set G : ℕ → ℤ := fun i => if i < L then P0 i else g (i - L) with hG
  have hGW : ∀ n, (0 : ℝ) ≤ G n ∧ (G n : ℝ) ≤ p.W := fun n => by
    by_cases h : n < L
    · simp only [hG, h, ite_true]; exact hP0W n
    · simp only [hG, h, ite_false]
      have := hgW (n - L)
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hGWz : ∀ n, 0 ≤ G n ∧ G n ≤ p.W := fun n =>
    ⟨by exact_mod_cast (hGW n).1, by exact_mod_cast (hGW n).2⟩
  have hGL : ∀ n, G (L + n) = g n := fun n => by simp [hG]
  have hXL : ∀ n, X q m G (L + n) = Y n := by
    intro n
    induction n with
    | zero => rw [hY0]; exact X_congr fun i hi => by simp only [hG]; simp [show i < L by omega]
    | succ n ih =>
      show child (X q m G (L + n)) (G (L + n)) = Y (n + 1)
      rw [ih, hGL, hYs]
  -- the limit is nonpositive on the interval
  have hPneg : ∀ b ∈ p.K, Pinf q m G b ≤ 0 := by
    intro b hbK
    have hb := hKsub hbK
    have hb0 : (0 : ℝ) < b := lt_trans one_pos hb
    obtain ⟨hr0, hr1⟩ := Live.inv_lt_one' hb
    have hs := (Live.summable_offsets hGW hr0 hr1).hasSum.tendsto_sum_nat
    have h1 : Tendsto (fun n => V q m b - ∑ i ∈ Finset.range (L + n + 1), (G i : ℝ) * b⁻¹ ^ i) atTop
        (𝓝 (Pinf q m G b)) := by
      have : Tendsto (fun n => L + n + 1) atTop atTop :=
        tendsto_atTop_mono (fun n => by show n ≤ L + n + 1; omega) tendsto_id
      exact (hs.comp this).const_sub _
    have h2 : Tendsto (fun n : ℕ => b⁻¹ ^ (L + n + 1) * (b * p.lim)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => L + n + 1) atTop atTop :=
        tendsto_atTop_mono (fun n => by show n ≤ L + n + 1; omega) tendsto_id
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp h3).mul_const (b * (p.lim : ℝ))
      simpa using this
    refine le_of_tendsto_of_tendsto' h1 h2 fun n => ?_
    have h3 : X q m G (L + n + 1) b ≤ b * p.lim := by
      show child (X q m G (L + n)) (G (L + n)) b ≤ _
      rw [hXL, hGL]
      obtain ⟨c, hc, hc2⟩ := hgl n
      have := hc.2 b hbK
      show b * (Y n b - g n) ≤ b * p.lim
      gcongr
      linarith
    rw [Live.X_closed hb0.ne'] at h3
    have h4 : b⁻¹ ^ (L + n + 1) * (b ^ (L + n + 1) *
        (V q m b - ∑ i ∈ Finset.range (L + n + 1), (G i : ℝ) * b⁻¹ ^ i)) ≤
        b⁻¹ ^ (L + n + 1) * (b * p.lim) := by gcongr
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, one_mul] at h4
  -- estimates at the marked levels
  set r₁ : ℝ := (p.b₁ : ℝ)⁻¹ with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁1 : r₁ < 1 := inv_lt_one_of_one_lt₀ b1
  set C : ℝ := p.W * r₁ / (1 - r₁) with hC
  have hC0 : 0 ≤ C := div_nonneg (mul_nonneg hW0 hr₁0.le) (by linarith)
  have hinv : ∀ b ∈ p.K, 0 < b⁻¹ ∧ b⁻¹ ≤ r₁ := fun b hbK => by
    have hb := hKsub hbK
    have hb0 : (0 : ℝ) < b := lt_trans one_pos hb
    exact ⟨by positivity, inv_anti₀ (by linarith) hbK.1⟩
  have hmark : ∀ j b N, MarkedAt p (Y j) b N → (g j = N ∨ g j = N - 1) →
      -(C * r₁ ^ (L + j)) ≤ Pinf q m G b ∧ (g j = N - 1 → 1 + (p.eps : ℝ) ≤ tail G b⁻¹ (L + j)) := by
    rintro j b N ⟨hb, hN1, hN2, hf1, hf2⟩ hor
    have hbK : b ∈ p.K := hb.1
    have hb1 := hKsub hbK
    have hb0 : (0 : ℝ) < b := lt_trans one_pos hb1
    obtain ⟨hi0, hi1⟩ := hinv b hbK
    have e := X_eq (q := q) (m := m) hGW hb1 (L + j)
    rw [hXL, hGL] at e
    have hP := hPneg b hbK
    have hbp : 0 < b ^ (L + j) := by positivity
    have ht : tail G b⁻¹ (L + j) ≤ C := by
      refine (tail_le hGW hi0.le (by linarith) _).trans ?_
      rw [hC]
      have : 0 < 1 - r₁ := by linarith
      gcongr
    have hle : ((g j : ℤ) : ℝ) ≤ N := by
      rcases hor with h | h <;> rw [h]
      push_cast; linarith
    refine ⟨?_, fun h => ?_⟩
    · have h1 : -C ≤ b ^ (L + j) * Pinf q m G b := by linarith
      have h2 : b⁻¹ ^ (L + j) * (b ^ (L + j) * Pinf q m G b) = Pinf q m G b := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, one_mul]
      rw [← h2]
      have h3 : b⁻¹ ^ (L + j) * -C ≤ b⁻¹ ^ (L + j) * (b ^ (L + j) * Pinf q m G b) := by gcongr
      have h4 : b⁻¹ ^ (L + j) * C ≤ r₁ ^ (L + j) * C := by gcongr
      linarith
    · have h1 : b ^ (L + j) * Pinf q m G b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbp.le hP
      rw [h] at e
      push_cast at e
      linarith
  have hsmall : ∀ e : ℝ, 0 < e → ∃ n₀, ∀ n, n₀ ≤ n → C * r₁ ^ n < e := by
    intro e he'
    have h1 : Tendsto (fun n : ℕ => C * r₁ ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₁0.le hr₁1).const_mul C
      simpa using this
    exact eventually_atTop.1 (h1.eventually (gt_mem_nhds he'))
  -- the double zero
  have hcontP : ContinuousOn (Pinf q m G) p.K := by
    refine ContinuousOn.sub ?_ ?_
    · intro b hb
      exact (Live.hasDerivAt_V (q := q) (m := m) (hKsub hb)).continuousAt.continuousWithinAt
    · refine continuousOn_tsum (u := fun n => (p.W : ℝ) * r₁ ^ n) (fun i => ?_)
        ((summable_geometric_of_lt_one hr₁0.le hr₁1).mul_left _) ?_
      · intro b hb
        have : b ≠ 0 := (lt_trans one_pos (hKsub hb)).ne'
        exact (continuousAt_const.mul ((continuousAt_inv₀ this).pow i)).continuousWithinAt
      · intro i b hb
        obtain ⟨h0, h1⟩ := hinv b hb
        rw [Real.norm_of_nonneg (mul_nonneg (hGW i).1 (by positivity))]
        exact mul_le_mul (hGW i).2 (by gcongr) (by positivity) hW0
  obtain ⟨β, hβK, hβ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 b12.le) hcontP
  have hβ0 : Pinf q m G β = 0 := by
    refine le_antisymm (hPneg β hβK) ?_
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨n₀, hn₀⟩ := hsmall (-Pinf q m G β) (by linarith)
    obtain ⟨j, hj, b, N, hbm, hor⟩ := hinf n₀
    have h1 := (hmark j b N hbm hor).1
    have h2 : Pinf q m G b ≤ Pinf q m G β := hβ hbm.1.1
    have h3 := hn₀ (L + j) (by omega)
    linarith
  -- it is interior
  have hend : ∀ b ∈ p.K, X q m P0 L b < 0 → b ≠ β := by
    rintro b hbK hneg rfl
    have hb1 := hKsub hbK
    have e := X_eq (q := q) (m := m) hGW hb1 (L + 0)
    rw [hXL, hY0, hβ0, mul_zero, zero_add] at e
    have h1 := (hGW (L + 0)).1
    have h2 := Live.tail_nonneg hGW (hinv b hbK).1.le (L + 0)
    linarith
  have hβ1 : (p.b₁ : ℝ) < β :=
    lt_of_le_of_ne hβK.1 (hend _ ⟨le_rfl, b12.le⟩ S.left)
  have hβ2 : β < p.b₂ :=
    lt_of_le_of_ne hβK.2 (hend _ ⟨b12.le, le_rfl⟩ S.right).symm
  have hβ1' : 1 < β := by linarith
  have hβpos : 0 < β := by linarith
  set t := β⁻¹ with ht
  have h0 : 0 < t := by positivity
  have h1 : t < 1 := inv_lt_one_of_one_lt₀ hβ1'
  have htr : t < r₁ := inv_strictAnti₀ (by linarith) hβ1
  have hti : t⁻¹ = β := inv_inv β
  -- the series
  have hq2 : 2 ≤ q ^ 2 := by nlinarith
  have hcast : ((q ^ 2 - 2 + k : ℕ) : ℤ) = (q : ℤ) ^ 2 - 2 + k := by push_cast [Nat.cast_sub hq2]; ring
  set h : ℕ := q ^ 2 - 2 + k with hh
  have hhm : (h : ℤ) - m = p.W := by rw [hcast, hm, hWz]; ring
  have hm1 : 1 ≤ m := by rw [hm]; nlinarith
  set c := sq q (fun j => m + G j) with hc
  have hdig : ∀ j, m ≤ m + G j ∧ m + G j ≤ h := fun j => by
    have := hGWz j
    constructor <;> linarith
  have hB : Bdd h c := by
    intro n
    match n with
    | 0 => simp only [hc, sq]; rw [abs_one]; linarith
    | 1 => simp only [hc, sq]; rw [abs_neg, abs_of_nonneg (by linarith), hcast]; nlinarith
    | n + 2 =>
      simp only [hc, sq]
      have := hdig n
      rw [abs_le]
      constructor <;> linarith
  have hval : ∀ z, 0 < z → z < 1 → rval c z = -(z ^ 2 * Pinf q m G z⁻¹) := fun z hz0 hz1 => by
    rw [hc, rval_sq hB hz0 hz1]
    exact Live.F_eq hGW hz0 hz1
  have hz : rval c t = 0 := by rw [hval t h0 h1, hti, hβ0]; simp
  have hd : rder c t = 0 := rder_eq_zero hB h0 h1 hz (by
    have h2 : ContinuousAt (fun s : ℝ => s⁻¹) t := continuousAt_inv₀ h0.ne'
    have h3 : Ioo (p.b₁ : ℝ) p.b₂ ∈ 𝓝 t⁻¹ := by rw [hti]; exact Ioo_mem_nhds hβ1 hβ2
    filter_upwards [Ioo_mem_nhds h0 h1, h2.preimage_mem_nhds h3] with s hs hs'
    rw [hval s hs.1 hs.2]
    have h4 := hPneg s⁻¹ ⟨hs'.1.le, hs'.2.le⟩
    nlinarith [sq_nonneg s])
  have hhr : (((h : ℕ) : ℤ) : ℝ) = (q : ℝ) ^ 2 - 2 + k := by rw [hcast]; push_cast; ring
  have hl : (((h : ℤ) - m : ℤ) : ℝ) = 2 * q - 2 := by rw [hhm, hWz]; push_cast; ring
  have R : Ref h m c t := by
    have I1' : (2 * (q : ℝ) - 2) * r₁ / (1 - r₁) < 2 := by rw [hr₁]; exact_mod_cast I1
    have I2' : (2 * (q : ℝ) - 2) * r₁ ^ 2 / (1 - r₁) ^ 2 < 1 := by rw [hr₁]; exact_mod_cast I2
    have I3' : 0 < 2 - (2 * (q : ℝ) - 2) * r₁ - 2 * ((q : ℝ) ^ 2 - 2 + k) * r₁ ^ 3 / (1 - r₁) ^ 2 := by
      rw [hr₁]; exact_mod_cast I3
    obtain ⟨J1, J2, J3⟩ := ineq_mono (by linarith : (0 : ℝ) ≤ 2 * q - 2)
      (by nlinarith [(by positivity : (0 : ℝ) ≤ k)] : (0 : ℝ) ≤ 2 * ((q : ℝ) ^ 2 - 2 + k)) h0 htr.le hr₁1 I1' I2' I3'
    refine ⟨hm1, by linarith [(hdig 0).1, (hdig 0).2], rfl, hB 1, fun j hj => ?_, h0, h1, hz, hd, ?_, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      exact hdig i
    · rw [hl]; exact J1
    · rw [hl]; exact J2
    · have e : ((2 * (h : ℤ) : ℤ) : ℝ) = 2 * ((q : ℝ) ^ 2 - 2 + k) := by
        rw [← hhr]; push_cast; ring
      rw [hl, e]; exact J3
  refine ⟨t, ?_, ?_, _, _, R, ?_⟩
  · have : (p.b₂ : ℝ) ≤ q + 1 := by exact_mod_cast hqr
    rw [one_div]
    exact inv_strictAnti₀ hβpos (by linarith)
  · have : (q : ℝ) ≤ p.b₁ := by exact_mod_cast hql
    rw [one_div]
    exact inv_strictAnti₀ (by linarith) (by linarith)
  -- the levels
  have htail : ∀ j, ∑' i : ℕ, ((c (j + 2 + 1 + i) : ℝ) - m) * t ^ (i + 1) = tail G t j := fun j => by
    unfold tail
    refine tsum_congr fun i => ?_
    rw [show j + 2 + 1 + i = j + 1 + i + 2 by ring]
    simp only [hc, sq]
    push_cast
    ring
  have hSj : ∀ j, tail G t (L + j) = Y j β - g j := fun j => by
    have e := X_eq (q := q) (m := m) hGW hβ1' (L + j)
    rw [hXL, hGL, hβ0, mul_zero, zero_add] at e
    linarith
  by_cases hA : ∀ n, ∃ j, n ≤ j ∧ ∃ b N, MarkedAt p (Y j) b N ∧ g j = N - 1
  · -- infinitely many ascending levels
    right
    intro n
    set D : ℝ := p.W / (1 - r₁) ^ 2 with hD
    have hd1 : 0 < 1 - r₁ := by linarith
    have hD0 : 0 ≤ D := by positivity
    have hepos : 0 < (p.eps / (D + 1)) ^ 2 := by positivity
    obtain ⟨n₀, hn₀⟩ := hsmall _ hepos
    obtain ⟨j, hj, b, N, hbm, hor⟩ := hA (max n n₀)
    have hjn : n ≤ j := (le_max_left _ _).trans hj
    have hjn₀ : n₀ ≤ j := (le_max_right _ _).trans hj
    obtain ⟨e1, e2⟩ := hmark j b N hbm (Or.inr hor)
    have e2 := e2 hor
    refine ⟨L + j + 2, by omega, ?_, ?_⟩
    · show m + G (L + j) < h
      rw [hGL, hor]
      have := hbm.2.2.1
      linarith
    · rw [htail]
      have hbK : b ∈ p.K := hbm.1.1
      have hb1 := hKsub hbK
      have hb0 : (0 : ℝ) < b := lt_trans one_pos hb1
      obtain ⟨hi0, hi1⟩ := hinv b hbK
      have h2 := sq_le_rval hB (by simp only [hc, sq]; linarith [(hdig 0).1])
        (fun n hn => by
          obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
          simp only [hc, sq]; linarith [(hdig i).1]) hi0 (by linarith : b⁻¹ < 1) h0 h1 hz hd
      rw [hval _ hi0 (by linarith), inv_inv] at h2
      have h3 : (b⁻¹ - t) ^ 2 ≤ (p.eps / (D + 1)) ^ 2 := by
        have h4 : b⁻¹ ^ 2 ≤ 1 := by nlinarith
        have h5 := hn₀ (L + j) (by omega)
        have h6 := hPneg b hbK
        have h7 : -(b⁻¹ ^ 2 * Pinf q m G b) ≤ -Pinf q m G b := by nlinarith
        linarith
      have h4 : |b⁻¹ - t| ≤ p.eps / (D + 1) := abs_le_of_sq_le_sq h3 (by positivity)
      have h5 := tail_lip hGW hi0.le h0.le hi1 htr.le hr₁1 (L + j)
      have h6 : p.W * |b⁻¹ - t| / (1 - r₁) ^ 2 ≤ p.eps := by
        have e : (p.W : ℝ) * |b⁻¹ - t| / (1 - r₁) ^ 2 = D * |b⁻¹ - t| := by rw [hD]; ring
        rw [e]
        calc D * |b⁻¹ - t| ≤ D * (p.eps / (D + 1)) := by gcongr
          _ = p.eps * (D / (D + 1)) := by ring
          _ ≤ p.eps * 1 := by
            gcongr
            rw [div_le_one (by linarith)]
            linarith
          _ = p.eps := mul_one _
      linarith
  · -- all late marked levels are descending
    left
    simp only [not_forall, not_exists, not_and] at hA
    obtain ⟨n₀, hn₀⟩ := hA
    refine ⟨p.lim - 1 - p.lam, by linarith, fun n => ?_⟩
    obtain ⟨j, hj, b, N, hbm, hor⟩ := hinf (max n n₀)
    have hjn : n ≤ j := (le_max_left _ _).trans hj
    have hjn₀ : n₀ ≤ j := (le_max_right _ _).trans hj
    have hgj : g j = N := hor.resolve_right (hn₀ j hjn₀ b N hbm)
    refine ⟨L + j + 2, by omega, ?_, ?_⟩
    · show m < m + G (L + j)
      rw [hGL, hgj]
      have := hbm.2.1
      linarith
    · have hsum : Summable fun i : ℕ => ((c (L + j + 2 + 1 + i) : ℝ) - m) * t ^ (i + 1) := by
        refine (summable_tail hGW h0.le h1 (L + j)).congr fun i => ?_
        rw [show L + j + 2 + 1 + i = L + j + 1 + i + 2 by ring]
        simp only [hc, sq]
        push_cast
        ring
      have e : ∑' i : ℕ, ((((h : ℕ) : ℤ) : ℝ) - c (L + j + 2 + 1 + i)) * t ^ (i + 1) =
          p.W * t / (1 - t) - tail G t (L + j) := by
        rw [← htail, ← ((hasSum_geom_succ (p.W : ℝ) h0.le h1).sub hsum.hasSum).tsum_eq]
        refine tsum_congr fun i => ?_
        have : (((h : ℕ) : ℤ) : ℝ) = p.W + m := by
          have : (h : ℤ) = p.W + m := by linarith
          rw [this]; push_cast; ring
        rw [this]
        ring
      rw [e, hSj, hgj]
      have h2 := hbm.1.2 β hβK
      have h3 := hbm.2.2.2.2
      have h4 : (p.lim : ℝ) ≤ p.W * t / (1 - t) := by
        have h5 : (p.W : ℝ) * t / (1 - t) = p.W / (β - 1) := by
          have : 1 - t = (β - 1) / β := by rw [ht]; field_simp
          rw [this, ht]
          have : β - 1 ≠ 0 := by linarith
          field_simp
        rw [h5, le_div_iff₀ (by linarith)]
        calc (p.lim : ℝ) * (β - 1) ≤ p.lim * (p.b₂ - 1) := by gcongr
          _ ≤ p.W := hlim
      linarith

end

end Pronic.Cascade
