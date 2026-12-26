import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Pronic.Clopen

/-!
# Infinitely many components at a live reference

`Radius.clopen_pair` turns the separation theorem into relatively clopen subsets of the core `𝒞_h`
(Lemma 4.3 of the paper).

`Ref.smallParts`: if infinitely many digits of a reference series can be lowered by one while raising
the later ones compensates with a margin (`Desc`), or can be raised by one while lowering the later
ones to `m` compensates (`Asc`), then the core `𝒞_h` has arbitrarily small nonempty clopen parts next
to the double zero `t` of the reference (Proposition 4.4 and Lemma 6.4). Hence every neighbourhood
of `t` contains infinitely many components of `𝒞_h`, and `𝒞_h` is not locally connected at `t`
(`SmallParts.accumulate`); in the second case `{t}` is a component (`singleton_of_small`). The
components can be taken with planar interior if the interior of `𝒞_h` is dense in it
(`interior_accumulate_of_small`).
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Filter Topology Set
open scoped ComplexConjugate

namespace Pronic.Cascade

noncomputable section

variable {m : ℤ} {a : ℕ → ℤ} {t ρ : ℝ} {H : ℕ}

/-! ### Zero sets of compact families, and coefficient blocks -/

/-- The qualifying zeros within `ρ` of `t` of the members of `S`. -/
def zeros (t ρ : ℝ) (S : Set (ℕ → ℤ)) : Set ℂ := {z | ‖z - t‖ ≤ ρ ∧ ∃ c ∈ S, Q c z}

theorem Radius.isClosed_zeros {h : ℤ} (P : Radius h m t ρ) {B : ℤ} {S : Set (ℕ → ℤ)}
    (hS : IsCompact S) (hB : ∀ c ∈ S, Bdd B c) : IsClosed (zeros t ρ S) := by
  have hρ := P.pos
  have h0 := P.lt0
  have h1 := P.lt1
  have hK : IsCompact (Metric.closedBall (t : ℂ) ρ ×ˢ S) := (isCompact_closedBall _ _).prod hS
  have hsub : Metric.closedBall (t : ℂ) ρ ×ˢ S ⊆ {p : ℂ × (ℕ → ℤ) | ‖p.1‖ ≤ t + ρ ∧ Bdd B p.2} := by
    rintro ⟨z, c⟩ ⟨hz, hc⟩
    refine ⟨?_, hB c hc⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - t) + t‖ := by ring_nf
      _ ≤ ‖z - t‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ ≤ t + ρ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
  have c1 := ((continuousOn_val B (by linarith) h1).mono hsub).preimage_isClosed_of_isClosed
    hK.isClosed (isClosed_singleton (x := (0 : ℂ)))
  have c2 := ((continuousOn_dval B (by linarith) h1).mono hsub).preimage_isClosed_of_isClosed
    hK.isClosed (isClosed_singleton (x := (0 : ℂ)))
  have hcomp := (hK.of_isClosed_subset (c1.inter c2) (fun p hp => hp.1.1)).image continuous_fst
  convert hcomp.isClosed using 1
  ext z
  constructor
  · rintro ⟨hz, c, hc, hQ⟩
    have hz' : z ∈ Metric.closedBall (t : ℂ) ρ := by rwa [Metric.mem_closedBall, dist_eq_norm]
    exact ⟨(z, c), ⟨⟨⟨hz', hc⟩, hQ.1⟩, ⟨⟨hz', hc⟩, hQ.2⟩⟩, rfl⟩
  · rintro ⟨⟨z', c⟩, ⟨⟨⟨hz', hc⟩, h2⟩, ⟨-, h3⟩⟩, rfl⟩
    exact ⟨by rwa [Metric.mem_closedBall, dist_eq_norm] at hz', c, hc, h2, h3⟩

theorem isClopen_block (G : ℕ → ℤ) (N j : ℕ) : IsClopen (Block G N j) := by
  have e : Block G N j = ⋃ l ∈ Finset.Ico N j,
      ((⋂ i ∈ Finset.range l, {c : ℕ → ℤ | c i ∈ ({G i} : Set ℤ)}) ∩ {c | c l ∈ Iio (G l)}) := by
    ext c
    simp only [Block, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_Ico, Finset.mem_range,
      mem_singleton_iff, mem_Iio, exists_prop]
    constructor
    · rintro ⟨l, h1, h2, h3, h4⟩; exact ⟨l, ⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨l, ⟨h1, h2⟩, h3, h4⟩; exact ⟨l, h1, h2, h3, h4⟩
  rw [e]
  refine isClopen_biUnion_finset fun l _ => IsClopen.inter ?_ ⟨isClosed_coord _ _, isOpen_coord _ _⟩
  exact isClopen_biInter_finset fun i _ => ⟨isClosed_coord _ _, isOpen_coord _ _⟩

theorem isCompact_admissible (h : ℤ) : IsCompact {c : ℕ → ℤ | Bdd h c ∧ 1 ≤ c 0} :=
  (isCompact_bdd h).inter_right (isClosed_coord 0 (Ici 1))

/-- Near `t` the core consists of qualifying zeros of admissible series. -/
theorem Radius.cover (P : Radius H m t ρ) :
    Metric.ball (t : ℂ) ρ ∩ Spec.C H ⊆ zeros t ρ {c | Bdd H c ∧ 1 ≤ c 0} := by
  refine Subset.trans Metric.isOpen_ball.inter_closure (closure_minimal ?_
    (P.isClosed_zeros (isCompact_admissible H) fun c hc => hc.1))
  rintro z ⟨hz, hzR, hi⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  obtain ⟨c, h1, h2, h3⟩ := exists_seq_of_root hzR hi (P.norm_lt hz.le)
  exact ⟨hz.le, c, ⟨h1, h2⟩, h3⟩

/-- The zeros of a localized block and the rest of `S` are separated by closed sets. Here `S` is the
core, or any other set that consists of qualifying zeros near `t`. -/
theorem Radius.clopen_pair (P : Radius H m t ρ) {S : Set ℂ}
    (hS : Metric.ball (t : ℂ) ρ ∩ S ⊆ zeros t ρ {c | Bdd H c ∧ 1 ≤ c 0})
    {G : ℕ → ℤ} {τ : ℝ} (hG : Near H m t ρ G τ)
    {N j : ℕ} (hN : 2 ≤ N) (hGN : m < G N) (hGj : m < G j) {ε : ℝ} (hε : ε ≤ ρ)
    (hloc : ∀ c ∈ Block G N j, Bdd H c → 1 ≤ c 0 → ∀ z : ℂ, ‖z - t‖ ≤ ρ → Q c z → ‖z - t‖ < ε) :
    ∃ K L : Set ℂ, IsClosed K ∧ IsClosed L ∧ Disjoint K L ∧ S ⊆ K ∪ L ∧
      K ⊆ Metric.ball (t : ℂ) ε ∧
      ∀ c ∈ Block G N j, Bdd H c → 1 ≤ c 0 → ∀ z : ℂ, ‖z - t‖ ≤ ρ → Q c z → z ∈ K := by
  have hA := isCompact_admissible (H : ℤ)
  have hb := isClopen_block G N j
  refine ⟨zeros t ρ ({c | Bdd H c ∧ 1 ≤ c 0} ∩ Block G N j),
    zeros t ρ ({c | Bdd H c ∧ 1 ≤ c 0} ∩ (Block G N j)ᶜ) ∪ (Metric.ball (t : ℂ) ρ)ᶜ,
    P.isClosed_zeros (hA.inter_right hb.isClosed) fun c hc => hc.1.1,
    (P.isClosed_zeros (hA.inter_right hb.compl.isClosed) fun c hc => hc.1.1).union
      Metric.isOpen_ball.isClosed_compl, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨hz, c', ⟨⟨h1, h2⟩, h3⟩, h4⟩ (⟨-, c, ⟨⟨h5, h6⟩, h7⟩, h8⟩ | hz2)
    · exact P.separation hG hN hGN hGj h5 h6 h1 h2 h7 h3 hz h8 h4
    · apply hz2
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le (hloc c' h3 h1 h2 z hz h4) hε
  · intro z hz
    by_cases hzb : z ∈ Metric.ball (t : ℂ) ρ
    · obtain ⟨h1, c, h2, h3⟩ := hS ⟨hzb, hz⟩
      by_cases hc : c ∈ Block G N j
      · exact Or.inl ⟨h1, c, ⟨h2, hc⟩, h3⟩
      · exact Or.inr (Or.inl ⟨h1, c, ⟨h2, hc⟩, h3⟩)
    · exact Or.inr (Or.inr hzb)
  · rintro z ⟨hz, c, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact hloc c h3 h1 h2 z hz h4
  · intro c hc h1 h2 z hz hQ
    exact ⟨hz, c, ⟨⟨h1, h2⟩, hc⟩, hQ⟩

/-! ### Real derivative -/

theorem hasDerivAt_rval {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (rval c) (rder c t / t) t := by
  obtain ⟨r, hr1, hr2⟩ := exists_between h1
  have hr0 : 0 < r := by linarith
  have hterm : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      HasDerivAt (fun x : ℝ => (c n : ℝ) * x ^ n) ((c n : ℝ) * ((n : ℝ) * y ^ (n - 1))) y :=
    fun n y _ => (hasDerivAt_pow n y).const_mul _
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      ‖(c n : ℝ) * ((n : ℝ) * y ^ (n - 1))‖ ≤ (B : ℝ) * (n * r ^ n / r) := by
    intro n y hy
    have hy' : |y| ≤ r := (abs_lt.2 hy).le
    have hB : (0 : ℝ) ≤ B := le_trans (abs_nonneg _) (abs_coeff_le hc 0)
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Nat.abs_cast]
    have h2 : (n : ℝ) * |y| ^ (n - 1) ≤ n * r ^ n / r := by
      rcases Nat.eq_zero_or_pos n with h3 | h3
      · simp [h3]
      · have : r ^ n / r = r ^ (n - 1) := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]
          field_simp
        rw [mul_div_assoc, this]
        gcongr
    exact mul_le_mul (abs_coeff_le hc n) h2 (by positivity) hB
  have h2 := hasDerivAt_tsum_of_isPreconnected (summable_u1 B hr0 hr2) isOpen_Ioo isPreconnected_Ioo
    hterm hbound (⟨by linarith, hr1⟩ : t ∈ Ioo (-r) r) (summable_rval hc h0 h1)
    (⟨by linarith, hr1⟩ : t ∈ Ioo (-r) r)
  refine h2.congr_deriv ?_
  unfold rder
  rw [← tsum_div_const]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with h3 | h3
  · simp [h3]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp <;> ring

/-- A zero at which a series does not change sign is a qualifying zero. -/
theorem rder_eq_zero {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hz : rval c t = 0) (hpos : ∀ᶠ s in 𝓝 t, 0 ≤ rval c s) : rder c t = 0 := by
  have hmin : IsLocalMin (rval c) t := by
    filter_upwards [hpos] with s hs
    rwa [hz]
  have := hmin.hasDerivAt_eq_zero (hasDerivAt_rval hc h0 h1)
  rcases div_eq_zero_iff.1 this with h | h
  · exact h
  · linarith

/-! ### Live references -/

/-- Infinitely many digits can be lowered by one, with margin `η`, when the later ones are raised
to `h`. -/
def Desc (h m : ℤ) (a : ℕ → ℤ) (t : ℝ) : Prop := ∃ η : ℝ, 0 < η ∧ ∀ n, ∃ N, n ≤ N ∧ m < a N ∧
  1 + η ≤ ∑' i : ℕ, ((h : ℝ) - a (N + 1 + i)) * t ^ (i + 1)

/-- Infinitely many digits can be raised by one when the later ones are lowered to `m`. -/
def Asc (h m : ℤ) (a : ℕ → ℤ) (t : ℝ) : Prop := ∀ n, ∃ N, n ≤ N ∧ a N < h ∧
  1 ≤ ∑' i : ℕ, ((a (N + 1 + i) : ℝ) - m) * t ^ (i + 1)

theorem rval_cons {B : ℤ} {E : ℕ → ℤ} (hE : Bdd B E) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    rval E t = E 0 + ∑' i : ℕ, (E (i + 1) : ℝ) * t ^ (i + 1) := by
  unfold rval
  rw [(summable_rval hE h0 h1).tsum_eq_zero_add]
  simp

/-- The conclusion for one radius: a clopen part of the core inside the ball of radius `ε`. -/
def SmallClopen (S : Set ℂ) (w : ℂ) (ε : ℝ) : Prop := ∃ K L : Set ℂ, IsClosed K ∧ IsClosed L ∧
  Disjoint K L ∧ S ⊆ K ∪ L ∧ K ⊆ Metric.ball w ε ∧ (K ∩ S).Nonempty

/-- The same with `w` itself in the clopen part. -/
def SmallClopenAt (S : Set ℂ) (w : ℂ) (ε : ℝ) : Prop := ∃ K L : Set ℂ, IsClosed K ∧ IsClosed L ∧
  Disjoint K L ∧ S ⊆ K ∪ L ∧ K ⊆ Metric.ball w ε ∧ w ∈ K ∧ w ∈ S

theorem SmallClopenAt.small {S : Set ℂ} {w : ℂ} {ε : ℝ} (h : SmallClopenAt S w ε) :
    SmallClopen S w ε := by
  obtain ⟨K, L, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨K, L, h1, h2, h3, h4, h5, w, h6, h7⟩

theorem Ref.a0_pos {h : ℤ} (R : Ref h m a t) : 1 ≤ a 0 := by rw [R.a0]

/-- The tails that are at least `η` at `t` are positive on a neighbourhood of `t`. -/
theorem Ref.tails_pos (R : Ref H m a t) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ E : ℕ → ℤ,
    Bdd (2 * H) E → η ≤ (val E t).re → ∀ s : ℝ, |s - t| ≤ δ → 0 < rval E s := by
  have hcontE : ContinuousOn (fun E : ℕ → ℤ => (val E t).re) {E | Bdd (2 * H) E} := by
    intro E hE
    refine (Complex.continuous_re.tendsto _).comp (tendsto_val R.norm_t hE tendsto_const_nhds
      (nhdsWithin_le_nhds : 𝓝[{E | Bdd (2 * H) E}] E ≤ 𝓝 E) ?_)
    exact self_mem_nhdsWithin
  have hKE : IsCompact ({E : ℕ → ℤ | Bdd (2 * H) E} ∩ (fun E => (val E t).re) ⁻¹' Ici η) :=
    (isCompact_bdd _).of_isClosed_subset
      (hcontE.preimage_isClosed_of_isClosed (isCompact_bdd _).isClosed isClosed_Ici) inter_subset_left
  have htube := hKE.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun s E => Bdd (2 * H) E → 0 < (val E (s : ℂ)).re) (by
      rintro E ⟨hE, hEη⟩
      set l := 𝓝 ((t, E) : ℝ × (ℕ → ℤ)) ⊓ 𝓟 {p | Bdd (2 * H) p.2}
      have hmono : l ≤ 𝓝 (t, E) := inf_le_left
      have t1 : Tendsto (fun p : ℝ × (ℕ → ℤ) => ((p.1 : ℝ) : ℂ)) l (𝓝 (t : ℂ)) :=
        ((Complex.continuous_ofReal.comp continuous_fst).tendsto (t, E)).mono_left hmono
      have t2 : Tendsto (fun p : ℝ × (ℕ → ℤ) => p.2) l (𝓝 E) :=
        (continuous_snd.tendsto (t, E)).mono_left hmono
      have hS : ∀ᶠ p in l, Bdd (2 * H) p.2 :=
        eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
      have v := (Complex.continuous_re.tendsto _).comp (tendsto_val R.norm_t hE t1 t2 hS)
      have hEη' : η ≤ (val E t).re := hEη
      exact eventually_inf_principal.1 (v.eventually (lt_mem_nhds (by linarith : 0 < (val E t).re))))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 htube
  refine ⟨δ, hδ, fun E hE hEη s hs => ?_⟩
  rw [rval_eq_re]
  exact hδ' (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hs) _ ⟨hE, hEη⟩ hE

/-- At a descending level `N`, the digit `a_N` can be lowered by one and the later ones raised to
`H`, and the series stays positive near `t`. -/
theorem Ref.desc_series (R : Ref H m a t) (P : Radius H m t ρ) {η δ : ℝ}
    (hδ' : ∀ E : ℕ → ℤ, Bdd (2 * H) E → η ≤ (val E t).re → ∀ s : ℝ, |s - t| ≤ δ → 0 < rval E s)
    {N : ℕ} (hN2 : 2 ≤ N) (hNm : m < a N)
    (hNs : 1 + η ≤ ∑' i : ℕ, (((H : ℤ) : ℝ) - a (N + 1 + i)) * t ^ (i + 1)) :
    ∃ c : ℕ → ℤ, (∀ i < N, c i = a i) ∧ c N = a N - 1 ∧ (∀ i, N < i → c i = H) ∧ Bdd H c ∧
      ∀ s : ℝ, |s - t| ≤ ρ → |s - t| ≤ δ → 0 < rval c s := by
  have hm1 := R.m1
  have hmH := R.mh
  set c : ℕ → ℤ := fun i => if i < N then a i else if i = N then a N - 1 else H with hc
  have c1 : ∀ i < N, c i = a i := fun i hi => by simp [hc, hi]
  have c2 : c N = a N - 1 := by simp [hc]
  have c3 : ∀ i, N < i → c i = H := fun i hi => by simp [hc, not_lt.2 hi.le, hi.ne']
  have hcB : Bdd H c := fun i => by
    rcases lt_trichotomy i N with h | h | h
    · rw [c1 i h]; exact R.bdd i
    · rw [h, c2, abs_le]
      have := (R.dig N hN2).2
      constructor <;> omega
    · rw [c3 i h]; simp
  have hE : Bdd (2 * H) fun i => c (i + N) - a (i + N) := hcB.sub_shift R.bdd N
  have hEt : η ≤ (val (fun i => c (i + N) - a (i + N)) t).re := by
    rw [← rval_eq_re, rval_cons hE R.t0 R.t1]
    have e1 : ((c (0 + N) - a (0 + N) : ℤ) : ℝ) = -1 := by rw [zero_add, c2]; push_cast; ring
    have e2 : ∑' i : ℕ, ((c (i + 1 + N) - a (i + 1 + N) : ℤ) : ℝ) * t ^ (i + 1) =
        ∑' i : ℕ, (((H : ℤ) : ℝ) - a (N + 1 + i)) * t ^ (i + 1) := by
      refine tsum_congr fun i => ?_
      rw [c3 _ (by omega), show i + 1 + N = N + 1 + i by ring]
      push_cast
      ring
    rw [e1, e2]
    linarith
  refine ⟨c, c1, c2, c3, hcB, fun s hs hs' => ?_⟩
  obtain ⟨h0, h1⟩ := P.real hs
  have h2 := rval_sub_shift hcB R.bdd c1 h0 h1
  have h3 := P.nonneg R.bdd R.a0_pos (z := (t : ℂ)) (by simpa using P.pos.le) R.qual hs
  have h4 := hδ' _ hE hEt s hs'
  have h5 : 0 < s ^ N * rval (fun i => c (i + N) - a (i + N)) s := mul_pos (by positivity) h4
  linarith

/-- Descending levels at a height `h ≤ H` give small clopen parts of the core at height `H`, and in each of them
a nonreal zero `z` of an explicit polynomial of height `h`: its coefficients agree with those of the reference
below a degree `N`, the next one is lowered by one, and the later ones are equal to `h`, up to a degree `M`. -/
theorem Ref.desc_point {h : ℕ} (hh : h ≤ H) (R : Ref H m a t) (R' : Ref h m a t) (hD : Desc h m a t)
    {ε : ℝ} (hε : 0 < ε) : ∃ (K L : Set ℂ) (z : ℂ) (c : ℕ → ℤ) (N M : ℕ), IsClosed K ∧ IsClosed L ∧ Disjoint K L ∧
      Spec.C H ⊆ K ∪ L ∧ K ⊆ Metric.ball (t : ℂ) ε ∧ z ∈ K ∧ z.im ≠ 0 ∧ 2 ≤ N ∧ N < M ∧
      (∀ i < N, c i = a i) ∧ c N = a N - 1 ∧ (∀ i, N < i → c i = h) ∧ Bdd h c ∧ val (cut c M) z = 0 := by
  obtain ⟨ρ, P⟩ := R.exists_radius
  obtain ⟨ρ', P'⟩ := R'.exists_radius
  obtain ⟨η, hη, hlev⟩ := hD
  obtain ⟨δ, hδ, hδ'⟩ := R'.tails_pos hη
  obtain ⟨e, he0, he1, he2, he3, he4⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ ρ ∧ e ≤ ρ' ∧ e ≤ δ :=
    ⟨min (min ε ρ) (min ρ' δ), lt_min (lt_min hε P.pos) (lt_min P'.pos hδ),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨n₀, hn₀⟩ := R.localize P he0
  obtain ⟨n₁, hn₁⟩ := R'.exists_nonreal_cut P' he0 he3
  obtain ⟨N, hN, hNm, hNs⟩ := hlev (max (max n₀ n₁) 2)
  have hN0 : n₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : n₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨j, hj, hjm, -⟩ := hlev (N + 1)
  -- the reference itself serves as the series `G`
  have hG : Near H m t ρ a t := ⟨R.bdd, R.a0, fun j hj => (R.dig j hj).1, by simpa using P.pos.le, R.zero⟩
  obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, hKmem⟩ := P.clopen_pair P.cover hG hN2 hNm hjm he2
    (fun c hc hb _ z hz hQ => by
      obtain ⟨l, h1, -, h3, -⟩ := hc
      exact hn₀ c (fun i hi => h3 i (by omega)) hb z hz hQ)
  obtain ⟨c, c1, c2, c3, hcB, hpos⟩ := R'.desc_series P' hδ' hN2 hNm hNs
  obtain ⟨n₂, hn₂⟩ := hn₁ c (fun i hi => c1 i (by omega)) hcB fun s hs => hpos s (hs.trans he3) (hs.trans he4)
  obtain ⟨M, hM1, hM2⟩ : ∃ M, n₂ ≤ M ∧ N + 1 ≤ M := ⟨max n₂ (N + 1), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨z, hi, hz, hz0⟩ := hn₂ M hM1
  -- the polynomial is admissible at the height `H` as well
  have hcB' : Bdd H (cut c M) := Bdd.cut (fun i => (hcB i).trans (by exact_mod_cast hh)) M
  refine ⟨K, L, z, c, N, M, hK, hL, hdisj, hcov, hKb.trans (Metric.ball_subset_ball he1), ?_, hi, hN2, by omega,
    c1, c2, c3, hcB, hz0⟩
  refine hKmem (cut c M) ⟨N, le_rfl, by omega, fun i hi => ?_, ?_⟩ hcB' ?_ z (hz.trans he2)
    (Q_of_nonreal hcB' (P.norm_lt (hz.trans he2)) hi hz0)
  · rw [cut_of_le c (by omega), c1 i hi]
  · rw [cut_of_le c (by omega), c2]; omega
  · rw [cut_of_le c (Nat.zero_le _), c1 0 (by omega)]; exact R.a0_pos

/-- Descending levels give small clopen parts of the core. -/
theorem Ref.small_clopen_desc (R : Ref H m a t) (hD : Desc H m a t) {ε : ℝ} (hε : 0 < ε) :
    SmallClopen (Spec.C H) t ε := by
  obtain ⟨K, L, z, c, N, M, hK, hL, hd, hc, hb, hzK, hi, hN2, hNM, c1, -, -, hcB, hz0⟩ := R.desc_point le_rfl R hD hε
  refine ⟨K, L, hK, hL, hd, hc, hb, z, hzK, subset_closure ⟨?_, hi⟩⟩
  refine root_of_seq (hcB.cut M) ?_ (M := M) (fun i hi => cut_of_lt c hi) hz0
  rw [cut_of_le c (Nat.zero_le _), c1 0 (by omega)]
  exact R.a0_pos

/-- Ascending levels give small clopen parts that contain `t`, for every set that contains the core
and consists of qualifying zeros near `t`. -/
theorem Ref.small_clopen_asc' (R : Ref H m a t) (hA : Asc H m a t) {S : Set ℂ}
    (hS : ∀ ρ, Radius H m t ρ → Metric.ball (t : ℂ) ρ ∩ S ⊆ zeros t ρ {c | Bdd H c ∧ 1 ≤ c 0})
    (hCS : Spec.C H ⊆ S) {ε : ℝ} (hε : 0 < ε) : SmallClopenAt S t ε := by
  obtain ⟨ρ, P⟩ := R.exists_radius
  have hm1 := R.m1
  have hmH := R.mh
  have hρ := P.pos
  -- `t` belongs to the core
  have htC : (t : ℂ) ∈ Spec.C H := by
    rw [Spec.C, Metric.mem_closure_iff]
    intro e he
    obtain ⟨e₁, h0, h1, h2⟩ : ∃ e₁ : ℝ, 0 < e₁ ∧ e₁ < e ∧ e₁ ≤ ρ :=
      ⟨min (e / 2) ρ, lt_min (by linarith) hρ, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
    obtain ⟨n₁, hn₁⟩ := Ref.exists_nonreal (R := R) P h0 h2
    obtain ⟨N, hN, hNh, -⟩ := hA (max n₁ 2)
    have hN1 : n₁ ≤ N := (le_max_left _ _).trans hN
    have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
    set c : ℕ → ℤ := fun i => if i = N then a N + 1 else a i with hc
    have c1 : ∀ i, i ≠ N → c i = a i := fun i hi => by simp [hc, hi]
    have c2 : c N = a N + 1 := by simp [hc]
    have hcB : Bdd H c := fun i => by
      by_cases h : i = N
      · rw [h, c2, abs_le]
        have := (R.dig N hN2).1
        constructor <;> omega
      · rw [c1 i h]; exact R.bdd i
    have hc0 : 1 ≤ c 0 := by rw [c1 0 (by omega)]; exact R.a0_pos
    have hpos : ∀ s : ℝ, |s - t| ≤ e₁ → 0 < rval c s := by
      intro s hs
      obtain ⟨h0, h1⟩ := P.real (hs.trans h2)
      have h3 := rval_sub_shift hcB R.bdd (k := N) (fun i hi => c1 i hi.ne) h0 h1
      have h4 := P.nonneg R.bdd R.a0_pos (z := (t : ℂ)) (by simpa using hρ.le) R.qual (hs.trans h2)
      have h5 : rval (fun i => c (i + N) - a (i + N)) s = 1 := by
        rw [rval_cons (hcB.sub_shift R.bdd N) h0 h1]
        have e2 : ∀ i : ℕ, ((c (i + 1 + N) - a (i + 1 + N) : ℤ) : ℝ) * s ^ (i + 1) = 0 := fun i => by
          rw [c1 _ (by omega)]; simp
        simp only [e2, tsum_zero, add_zero, zero_add, c2]
        push_cast; ring
      rw [h5, mul_one] at h3
      have : 0 < s ^ N := by positivity
      linarith
    obtain ⟨c', z, -, -, -, hi, hz, hzR, -⟩ := hn₁ c (fun i hi => c1 i (by omega)) hcB hc0 hpos 0
    refine ⟨z, ⟨hzR, hi⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt hz h1
  obtain ⟨ε₁, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ ρ :=
    ⟨min ε ρ, lt_min hε hρ, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨n₀, hn₀⟩ := R.localize P he0
  -- series close to the reference are positive at `t + ρ`
  have hright : |t + ρ - t| ≤ ρ := by rw [add_sub_cancel_left, abs_of_pos hρ]
  have hposr : 0 < rval a (t + ρ) :=
    P.rval_pos R.bdd R.a0_pos (z := (t : ℂ)) (by simpa using hρ.le) R.qual hright (by
      intro h
      have : t + ρ = t := by exact_mod_cast h
      linarith)
  obtain ⟨n₁, hn₁⟩ := exists_cylinder (eventually_rval_pos R.bdd (K := {t + ρ}) isCompact_singleton
    (fun s hs => by rw [mem_singleton_iff.1 hs]; exact P.real hright)
    (fun s hs => by rw [mem_singleton_iff.1 hs]; exact hposr))
  obtain ⟨N, hN, hNh, hNs⟩ := hA (max (max n₀ n₁) 2)
  have hN0 : n₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : n₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNm := (R.dig N hN2).1
  -- the lowest series above the reference at degree `N`
  set f : ℕ → ℤ := fun i => if i < N then a i else if i = N then a N + 1 else m with hf
  have f1 : ∀ i < N, f i = a i := fun i hi => by simp [hf, hi]
  have f2 : f N = a N + 1 := by simp [hf]
  have f3 : ∀ i, N < i → f i = m := fun i hi => by simp [hf, not_lt.2 hi.le, hi.ne']
  have hfB : Bdd H f := fun i => by
    rcases lt_trichotomy i N with h | h | h
    · rw [f1 i h]; exact R.bdd i
    · rw [h, f2, abs_le]; constructor <;> omega
    · rw [f3 i h, abs_le]; constructor <;> omega
  have hft : rval f t ≤ 0 := by
    have h3 := rval_sub_shift hfB R.bdd f1 R.t0 R.t1
    rw [R.zero, sub_zero, rval_cons (hfB.sub_shift R.bdd N) R.t0 R.t1] at h3
    have e1 : ((f (0 + N) - a (0 + N) : ℤ) : ℝ) = 1 := by rw [zero_add, f2]; push_cast; ring
    have e2 : ∑' i : ℕ, ((f (i + 1 + N) - a (i + 1 + N) : ℤ) : ℝ) * t ^ (i + 1) =
        -∑' i : ℕ, ((a (N + 1 + i) : ℝ) - m) * t ^ (i + 1) := by
      rw [← tsum_neg]
      refine tsum_congr fun i => ?_
      rw [f3 _ (by omega), show i + 1 + N = N + 1 + i by ring]
      push_cast
      ring
    rw [e1, e2] at h3
    rw [h3]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg R.t0.le _) (by linarith)
  -- it takes a negative value near `t`
  obtain ⟨s₀, hs₀, hs₀'⟩ : ∃ s₀ : ℝ, |s₀ - t| ≤ ρ ∧ rval f s₀ < 0 := by
    rcases hft.lt_or_eq with h | h
    · exact ⟨t, by simpa using hρ.le, h⟩
    · by_contra hcon
      simp only [not_exists, not_and, not_lt] at hcon
      have h2 : rder f t = 0 := rder_eq_zero hfB R.t0 R.t1 h (by
        filter_upwards [Metric.closedBall_mem_nhds t hρ] with s hs
        exact hcon s (by rwa [Metric.mem_closedBall, Real.dist_eq] at hs))
      have h3 := R.unique hfB (by rw [f1 0 (by omega)]; exact R.a0_pos) ((Q_ofReal R.t0.ne').2 ⟨h, h2⟩)
      have := congrFun h3 N
      rw [f2] at this
      omega
  obtain ⟨hs1, hs2⟩ := P.real hs₀
  -- raise one far digit by one
  obtain ⟨j, hj1, hj2⟩ : ∃ j, N < j ∧ s₀ ^ j < -rval f s₀ := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hs1.le hs2).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < -rval f s₀))
    obtain ⟨j, h1, h2⟩ := (this.and (eventually_gt_atTop N)).exists
    exact ⟨j, h2, h1⟩
  set G : ℕ → ℤ := fun i => if i = j then m + 1 else f i with hGdef
  have g1 : ∀ i, i ≠ j → G i = f i := fun i hi => by simp [hGdef, hi]
  have g2 : G j = m + 1 := by simp [hGdef]
  have hGB : Bdd H G := fun i => by
    by_cases h : i = j
    · rw [h, g2, abs_le]; constructor <;> omega
    · rw [g1 i h]; exact hfB i
  have hGs : rval G s₀ < 0 := by
    have h3 := rval_sub_shift hGB hfB (k := j) (fun i hi => g1 i hi.ne) hs1 hs2
    have h5 : rval (fun i => G (i + j) - f (i + j)) s₀ = 1 := by
      rw [rval_cons (hGB.sub_shift hfB j) hs1 hs2]
      have e2 : ∀ i : ℕ, ((G (i + 1 + j) - f (i + 1 + j) : ℤ) : ℝ) * s₀ ^ (i + 1) = 0 := fun i => by
        rw [g1 _ (by omega)]; simp
      simp only [e2, tsum_zero, add_zero, zero_add, g2, f3 j hj1]
      push_cast; ring
    rw [h5, mul_one] at h3
    linarith
  have hGa : ∀ i < N, G i = a i := fun i hi => by rw [g1 i (by omega), f1 i hi]
  have hGr : 0 < rval G (t + ρ) := hn₁ G (fun i hi => hGa i (by omega)) hGB _ rfl
  -- hence a real zero near `t`
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : ℝ, |τ - t| ≤ ρ ∧ rval G τ = 0 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hs₀
    have hle : s₀ ≤ t + ρ := by linarith
    have hcont : ContinuousOn (rval G) (Icc s₀ (t + ρ)) := fun s hs =>
      (hasDerivAt_rval hGB (by linarith [hs.1]) (by linarith [hs.2, P.lt1])).continuousAt.continuousWithinAt
    obtain ⟨τ, hτ, h0⟩ := intermediate_value_Icc hle hcont ⟨hGs.le, hGr.le⟩
    exact ⟨τ, by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2], h0⟩
  have hG : Near H m t ρ G τ := by
    refine ⟨hGB, by rw [hGa 0 (by omega)]; exact R.a0, fun i hi => ?_, hτ1, hτ2⟩
    by_cases h : i = j
    · rw [h, g2]; omega
    · rw [g1 i h]
      rcases lt_trichotomy i N with h' | h' | h'
      · rw [f1 i h']; exact (R.dig i hi).1
      · rw [h', f2]; omega
      · rw [f3 i h']
  have hGN : G N = a N + 1 := by rw [g1 N (by omega), f2]
  obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, hKmem⟩ := P.clopen_pair (hS ρ P) hG hN2 (j := j)
    (by rw [hGN]; omega) (by rw [g2]; omega) he2 (fun c hc hb _ z hz hQ => by
      obtain ⟨l, h1, -, h3, -⟩ := hc
      exact hn₀ c (fun i hi => by rw [h3 i (by omega), hGa i (by omega)]) hb z hz hQ)
  refine ⟨K, L, hK, hL, hdisj, hcov, hKb.trans (Metric.ball_subset_ball he1), ?_, hCS htC⟩
  exact hKmem a ⟨N, le_rfl, hj1, fun i hi => (hGa i hi).symm, by rw [hGN]; omega⟩ R.bdd R.a0_pos t
    (by simpa using hρ.le) R.qual

/-- Ascending levels give small clopen parts of the core that contain `t`. -/
theorem Ref.small_clopen_asc (R : Ref H m a t) (hA : Asc H m a t) {ε : ℝ} (hε : 0 < ε) :
    SmallClopenAt (Spec.C H) t ε :=
  R.small_clopen_asc' hA (fun _ P => P.cover) Subset.rfl hε

/-- The core `𝒞_H` has arbitrarily small nonempty clopen parts next to `w`. -/
def SmallParts (H : ℕ) (w : ℂ) : Prop := ∀ ε > 0, SmallClopen (Spec.C H) w ε

/-- The core `𝒞_H` has arbitrarily small clopen parts that contain its point `w`. -/
def SmallPartsAt (H : ℕ) (w : ℂ) : Prop := ∀ ε > 0, SmallClopenAt (Spec.C H) w ε

theorem SmallPartsAt.small {w : ℂ} (h : SmallPartsAt H w) : SmallParts H w := fun ε hε => (h ε hε).small

/-- **A live reference gives arbitrarily small clopen parts of the core next to its double zero.** -/
theorem Ref.smallParts (R : Ref H m a t) (hL : Desc H m a t ∨ Asc H m a t) : SmallParts H t :=
  hL.elim (fun h _ hε => R.small_clopen_desc h hε) (fun h _ hε => (R.small_clopen_asc h hε).small)

/-- `t` is the double zero of a live reference at height `H`. -/
def LiveAt (H : ℕ) (t : ℝ) : Prop :=
  ∃ (m : ℤ) (a : ℕ → ℤ), Ref H m a t ∧ (Desc H m a t ∨ Asc H m a t)

theorem LiveAt.smallParts {t : ℝ} (h : LiveAt H t) : SmallParts H t := by
  obtain ⟨m, a, R, hL⟩ := h
  exact R.smallParts hL

/-! ### From small clopen parts to components -/

/-- Every neighbourhood of `w` contains infinitely many components of `S`. -/
def ComponentsAccumulate (S : Set ℂ) (w : ℂ) : Prop :=
  ∀ ε > 0, {K | Spec.IsComponent S K ∧ K ⊆ Metric.ball w ε}.Infinite

theorem SmallClopen.component {T : Set ℂ} {w : ℂ} {ε : ℝ} (h : SmallClopen (closure T) w ε) :
    ∃ D, Spec.IsComponent (closure T) D ∧ D ⊆ Metric.ball w ε ∧ ∃ z ∈ D, z ∈ T := by
  obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, x, hxK, hxS⟩ := h
  have hxL : x ∈ Lᶜ := fun h => Set.disjoint_left.1 hdisj hxK h
  obtain ⟨z, hzL, hzT⟩ := mem_closure_iff.1 hxS _ hL.isOpen_compl hxL
  have hzS : z ∈ closure T := subset_closure hzT
  have hsub := connectedComponentIn_subset (closure T) z
  have hzD : z ∈ connectedComponentIn (closure T) z := mem_connectedComponentIn hzS
  have hDK : connectedComponentIn (closure T) z ⊆ K := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn K L hK hL
      (hsub.trans hcov) (by rw [hdisj.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h hzD) hzL
  exact ⟨_, ⟨z, hzS, rfl⟩, hDK.trans hKb, z, hzD, hzT⟩

theorem infinite_of_small {T : Set ℂ} {w : ℂ} (hw : w ∉ T)
    (h : ∀ ε > 0, SmallClopen (closure T) w ε) : ∀ ε > 0,
      {K | Spec.IsComponent (closure T) K ∧ K ⊆ Metric.ball w ε ∧ ∃ z ∈ K, z ∈ T}.Infinite := by
  intro ε hε hfin
  have h1 : ∀ D ∈ {K | Spec.IsComponent (closure T) K ∧ K ⊆ Metric.ball w ε ∧ ∃ z ∈ K, z ∈ T},
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ¬ (D ⊆ Metric.ball w δ ∧ ∃ z ∈ D, z ∈ T) := by
    intro D _
    by_cases hD : ∃ z ∈ D, z ∈ T
    · obtain ⟨z, hz, hzT⟩ := hD
      have hne : 0 < dist z w := dist_pos.2 fun h => hw (h ▸ hzT)
      filter_upwards [Ioo_mem_nhdsGT hne] with δ hδ
      rintro ⟨h2, -⟩
      have := h2 hz
      rw [Metric.mem_ball] at this
      linarith [hδ.2]
    · exact Eventually.of_forall fun δ h2 => hD h2.2
  have h2 := (hfin.eventually_all).2 h1
  obtain ⟨δ, hδ, hδ0, hδε⟩ := (h2.and (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨D, hD1, hD2, hD3⟩ := (h δ hδ0).component
  exact hδ D ⟨hD1, hD2.trans (Metric.ball_subset_ball hδε.le), hD3⟩ ⟨hD2, hD3⟩

theorem accumulate_of_small {T : Set ℂ} {w : ℂ} (hw : w ∉ T)
    (h : ∀ ε > 0, SmallClopen (closure T) w ε) : ComponentsAccumulate (closure T) w := by
  intro ε hε
  refine (infinite_of_small hw h ε hε).mono ?_
  rintro K ⟨h1, h2, -⟩
  exact ⟨h1, h2⟩

/-- If the set is the closure of its interior, the components can be taken with interior. -/
theorem interior_accumulate_of_small {T : Set ℂ} {w : ℂ} (hw : w ∉ T) (hT : IsOpen T)
    (h : ∀ ε > 0, SmallClopen (closure T) w ε) : Spec.InteriorComponentsAccumulate (closure T) w := by
  intro ε hε
  refine (infinite_of_small hw h ε hε).mono ?_
  rintro K ⟨⟨x, hx, rfl⟩, h2, z, hz, hzT⟩
  refine ⟨⟨x, hx, rfl⟩, ?_, h2⟩
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 hT z hzT
  have hsub : Metric.ball z δ ⊆ connectedComponentIn (closure T) x := by
    rw [connectedComponentIn_eq hz]
    exact (convex_ball z δ).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hδ)
      (hδT.trans subset_closure)
  exact ⟨z, interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hδ)⟩

/-- If `w` lies in arbitrarily small clopen parts, it is a component by itself. -/
theorem singleton_of_small {S : Set ℂ} {w : ℂ} (h : ∀ ε > 0, SmallClopenAt S w ε) :
    connectedComponentIn S w = {w} := by
  obtain ⟨-, -, -, -, -, -, -, -, hwS⟩ := h 1 one_pos
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 (mem_connectedComponentIn hwS))
  by_contra hne
  have hd : 0 < dist x w := dist_pos.2 hne
  obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, hwK, -⟩ := h _ hd
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn K L hK hL
    ((connectedComponentIn_subset S w).trans hcov) (by rw [hdisj.inter_eq, inter_empty]) with h' | h'
  · have := hKb (h' hx)
    rw [Metric.mem_ball] at this
    exact lt_irrefl _ this
  · exact Set.disjoint_left.1 hdisj hwK (h' (mem_connectedComponentIn hwS))

theorem not_locallyConnectedAt_of_small {T : Set ℂ} {w : ℂ} (hw : w ∉ T)
    (h : ∀ ε > 0, SmallClopen (closure T) w ε) : ¬ Spec.LocallyConnectedAt (closure T) w := by
  intro hlc
  obtain ⟨V, hVU, hVc, hVn⟩ := hlc univ univ_mem
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhdsWithin_iff.1 hVn
  have hVS : V ⊆ closure T := fun x hx => (hVU hx).2
  -- `V` lies in every small ball
  have hsmall : ∀ e, 0 < e → e ≤ δ → V ⊆ Metric.ball w e := by
    intro e he heδ
    obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, x, hxK, hxS⟩ := h e he
    have hxV : x ∈ V := hδV ⟨Metric.ball_subset_ball heδ (hKb hxK), hxS⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hVc.isPreconnected K L hK hL
      (hVS.trans hcov) (by rw [hdisj.inter_eq, inter_empty]) with h' | h'
    · exact h'.trans hKb
    · exact absurd (h' hxV) (Set.disjoint_left.1 hdisj hxK)
  obtain ⟨D, ⟨x, hx, hD⟩, hD2, z, hzD, hzT⟩ := (h δ hδ).component
  have hzS : z ∈ closure T := subset_closure hzT
  have hzV : z ∈ V := hδV ⟨hD2 hzD, hzS⟩
  have hne : 0 < dist z w := dist_pos.2 fun h => hw (h ▸ hzT)
  have := hsmall (min δ (dist z w)) (lt_min hδ hne) (min_le_left _ _) hzV
  rw [Metric.mem_ball, lt_min_iff] at this
  exact lt_irrefl _ this.2

/-- A component of `S` stays in the clopen part that contains one of its points. -/
theorem component_subset {S K L : Set ℂ} {z : ℂ} (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L)
    (hc : S ⊆ K ∪ L) (hzS : z ∈ S) (hzK : z ∈ K) : connectedComponentIn S z ⊆ K := by
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn K L hK hL
    ((connectedComponentIn_subset S z).trans hc) (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn hzS)) (Set.disjoint_left.1 hd hzK)

/-- Successive choices of radii. If a positive number `d e` belongs to every radius `e > 0`, there are radii
`e 0, e 1, …` that tend to `0` such that all radii after `e n` are at most `d (e n)`. -/
theorem exists_radii (d : ℝ → ℝ) (hd : ∀ e, 0 < e → 0 < d e) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ n k, n < k → e k ≤ d (e n) := by
  let e : ℕ → ℝ := fun n => Nat.rec 1 (fun _ x => min (x / 2) (d x)) n
  have e0 : e 0 = 1 := rfl
  have es : ∀ n, e (n + 1) = min (e n / 2) (d (e n)) := fun n => rfl
  have epos : ∀ n, 0 < e n := fun n => by
    induction n with
    | zero => rw [e0]; exact one_pos
    | succ n ih => rw [es]; exact lt_min (by linarith) (hd _ ih)
  have ele : ∀ n, e n ≤ (1 / 2 : ℝ) ^ n := fun n => by
    induction n with
    | zero => rw [e0, pow_zero]
    | succ n ih =>
      rw [es, pow_succ]
      exact (min_le_left _ _).trans (by linarith)
  have eanti : Antitone e := antitone_nat_of_succ_le fun n => by
    rw [es]
    exact (min_le_left _ _).trans (by linarith [epos n])
  refine ⟨e, epos, squeeze_zero (fun n => (epos n).le) ele
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)), fun n k hnk => ?_⟩
  have h : e k ≤ e (n + 1) := eanti hnk
  rw [es] at h
  exact h.trans (min_le_right _ _)

theorem ComponentsAccumulate.infinite {S : Set ℂ} {w : ℂ} (h : ComponentsAccumulate S w) :
    Spec.InfinitelyManyComponents S := by
  refine Set.Infinite.mono ?_ (h 1 one_pos)
  rintro K ⟨h1, -⟩
  exact h1

theorem ofReal_not_mem_nonreal (H : ℕ) (t : ℝ) : (t : ℂ) ∉ {z | z ∈ Spec.R H ∧ z.im ≠ 0} :=
  fun h => h.2 (Complex.ofReal_im t)

/-- Small clopen parts next to a real point give infinitely many components near it. -/
theorem SmallParts.accumulate {t : ℝ} (h : SmallParts H t) :
    ComponentsAccumulate (Spec.C H) t ∧ ¬ Spec.LocallyConnectedAt (Spec.C H) t :=
  ⟨accumulate_of_small (ofReal_not_mem_nonreal H t) h,
    not_locallyConnectedAt_of_small (ofReal_not_mem_nonreal H t) h⟩

end

end Pronic.Cascade
