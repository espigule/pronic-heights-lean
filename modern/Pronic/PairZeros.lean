import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Zeros of integer power series counted with their conjugates

For a bounded integer sequence `c` we use the power series `val c z = ∑ cₙ zⁿ`, its divided
difference `dval c z` at the pair `z, z̄` (the derivative if `z` is real) and the second divided
difference `sval c s z` at `s, z, z̄`. A point `z` is a *qualifying zero* of `c`, written `Q c z`, if
both `val c z` and `dval c z` vanish: a nonreal zero, or a real zero of multiplicity at least two.
This is the notion of Section 4 of the paper, in a form that is closed under limits by definition.

All sequences are functions `ℕ → ℤ` with a common bound `Bdd B c`; the space of sequences carries
the product topology, in which the set of sequences with a given bound is compact.
-/

open Filter Topology Set
open scoped ComplexConjugate

namespace Pronic.Cascade

noncomputable section

/-- All coefficients have modulus at most `B`. -/
def Bdd (B : ℤ) (c : ℕ → ℤ) : Prop := ∀ n, |c n| ≤ B

/-- Divided difference of `xⁿ` at `z, z̄`. -/
def dd (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => conj z * dd z n + z ^ n

/-- Second divided difference of `xⁿ` at `s, z, z̄`. -/
def sd (s z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => s * sd s z n + dd z n

def val (c : ℕ → ℤ) (z : ℂ) : ℂ := ∑' n, (c n : ℂ) * z ^ n
def dval (c : ℕ → ℤ) (z : ℂ) : ℂ := ∑' n, (c n : ℂ) * dd z n
def sval (c : ℕ → ℤ) (s z : ℂ) : ℂ := ∑' n, (c n : ℂ) * sd s z n

/-- `z` is a qualifying zero of `c`. -/
def Q (c : ℕ → ℤ) (z : ℂ) : Prop := val c z = 0 ∧ dval c z = 0

/-! ### Identities for monomials -/

theorem sub_mul_dd (z : ℂ) (n : ℕ) : (z - conj z) * dd z n = z ^ n - conj z ^ n := by
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    simp only [dd]
    linear_combination (conj z) * ih

theorem pow_eq_sd (s z : ℂ) (n : ℕ) :
    s ^ n = z ^ n + (s - z) * dd z n + (s - z) * (s - conj z) * sd s z n := by
  induction n with
  | zero => simp [dd, sd]
  | succ n ih =>
    simp only [dd, sd]
    linear_combination s * ih

theorem dd_add (z : ℂ) (n k : ℕ) : dd z (n + k) = conj z ^ k * dd z n + z ^ n * dd z k := by
  induction k with
  | zero => simp [dd]
  | succ k ih =>
    rw [← add_assoc]
    simp only [dd]
    rw [ih]
    ring

theorem ofReal_mul_dd (t : ℝ) (n : ℕ) : (t : ℂ) * dd t n = n * (t : ℂ) ^ n := by
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    simp only [dd, Complex.conj_ofReal]
    push_cast
    linear_combination (t : ℂ) * ih

theorem ofReal_mul_sd (t : ℝ) (n : ℕ) :
    2 * (t : ℂ) ^ 2 * sd t t n = n * (n - 1) * (t : ℂ) ^ n := by
  induction n with
  | zero => simp [sd]
  | succ n ih =>
    simp only [sd]
    have h := ofReal_mul_dd t n
    push_cast
    linear_combination (t : ℂ) * ih + 2 * (t : ℂ) * h

/-! ### Bounds and summability -/

theorem norm_dd_le {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖dd z n‖ ≤ n * r ^ n / r := by
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    have h1 : ‖conj z * dd z n‖ ≤ r * (n * r ^ n / r) := by
      rw [norm_mul, RCLike.norm_conj]
      gcongr
    have h2 : ‖z ^ n‖ ≤ r ^ n := by
      rw [norm_pow]; gcongr
    calc ‖dd z (n + 1)‖ ≤ ‖conj z * dd z n‖ + ‖z ^ n‖ := norm_add_le _ _
      _ ≤ r * (n * r ^ n / r) + r ^ n := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) / r := by push_cast; field_simp; ring

theorem norm_sd_le {s z : ℂ} {r : ℝ} (hr : 0 < r) (hs : ‖s‖ ≤ r) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖sd s z n‖ ≤ n ^ 2 * r ^ n / r ^ 2 := by
  induction n with
  | zero => simp [sd]
  | succ n ih =>
    have h1 : ‖s * sd s z n‖ ≤ r * (n ^ 2 * r ^ n / r ^ 2) := by
      rw [norm_mul]
      gcongr
    calc ‖sd s z (n + 1)‖ ≤ ‖s * sd s z n‖ + ‖dd z n‖ := norm_add_le _ _
      _ ≤ r * (n ^ 2 * r ^ n / r ^ 2) + n * r ^ n / r := add_le_add h1 (norm_dd_le hr hz n)
      _ = ((n : ℝ) ^ 2 + n) * r ^ (n + 1) / r ^ 2 := by field_simp; ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) / r ^ 2 := by
        gcongr
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem summable_u0 (B : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ => B * r ^ n :=
  (summable_geometric_of_lt_one hr0.le hr1).mul_left B

theorem summable_u1 (B : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ => B * (n * r ^ n / r) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_of_nonneg hr0.le])
  simp only [pow_one] at h
  exact (h.div_const r).mul_left B

theorem summable_u2 (B : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ => B * (n ^ 2 * r ^ n / r ^ 2) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r) (by rwa [Real.norm_of_nonneg hr0.le])
  exact (h.div_const _).mul_left B

theorem norm_term {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) (n : ℕ) {w : ℂ} {u : ℝ} (hw : ‖w‖ ≤ u) :
    ‖(c n : ℂ) * w‖ ≤ B * u := by
  rw [norm_mul, Complex.norm_intCast]
  have h1 : |(c n : ℝ)| ≤ B := by exact_mod_cast hc n
  have h2 : 0 ≤ (B : ℝ) := le_trans (abs_nonneg _) h1
  exact mul_le_mul h1 hw (norm_nonneg _) h2

theorem summable_val {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => (c n : ℂ) * z ^ n := by
  obtain ⟨r, h1, h2⟩ := exists_between hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) h1
  exact Summable.of_norm_bounded (g := _) (summable_u0 B hr h2) fun n =>
    norm_term hc n (by rw [norm_pow]; gcongr)

theorem summable_dval {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => (c n : ℂ) * dd z n := by
  obtain ⟨r, h1, h2⟩ := exists_between hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) h1
  exact Summable.of_norm_bounded (g := _) (summable_u1 B hr h2) fun n => norm_term hc n (norm_dd_le hr h1.le n)

theorem summable_sval {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun n => (c n : ℂ) * sd s z n := by
  obtain ⟨r, h1, h2⟩ := exists_between (max_lt hs hz)
  have hr : 0 < r := lt_of_le_of_lt (le_trans (norm_nonneg _) (le_max_left _ _)) h1
  exact Summable.of_norm_bounded (g := _) (summable_u2 B hr h2) fun n =>
    norm_term hc n (norm_sd_le hr (le_trans (le_max_left _ _) h1.le) (le_trans (le_max_right _ _) h1.le) n)

/-- Taylor formula at a pair: `f(s) = f(z) + (s-z) f[z,z̄] + (s-z)(s-z̄) f[s,z,z̄]`. -/
theorem val_taylor {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {s z : ℂ} (hs : ‖s‖ < 1) (hz : ‖z‖ < 1) :
    val c s = val c z + (s - z) * dval c z + (s - z) * (s - conj z) * sval c s z := by
  unfold val dval sval
  have h0 := summable_val hc hz
  have h1 := summable_dval hc hz
  have h2 := summable_sval hc hs hz
  rw [← tsum_mul_left, ← tsum_mul_left, ← h0.tsum_add (h1.mul_left _),
    ← (h0.add (h1.mul_left _)).tsum_add (h2.mul_left _)]
  refine tsum_congr fun n => ?_
  rw [pow_eq_sd s z n]
  ring

/-- A nonreal zero of a real series is a qualifying zero. -/
theorem Q_of_nonreal {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {z : ℂ} (hz : ‖z‖ < 1) (hi : z.im ≠ 0)
    (h : val c z = 0) : Q c z := by
  refine ⟨h, ?_⟩
  have h1 : (z - conj z) * dval c z = val c z - conj (val c z) := by
    unfold val dval
    rw [← tsum_mul_left, Complex.conj_tsum, ← (summable_val hc hz).tsum_sub]
    · refine tsum_congr fun n => ?_
      have := sub_mul_dd z n
      simp only [map_mul, map_pow, map_intCast]
      linear_combination (c n : ℂ) * this
    · have h2 : ‖conj z‖ < 1 := by rwa [RCLike.norm_conj]
      refine (summable_val hc h2).congr fun n => ?_
      simp
  rw [h, map_zero, sub_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exfalso
    apply hi
    have := congrArg Complex.im h2
    simp at this
    linarith
  · exact h2

/-! ### Shifting: the difference of two sequences with a common initial block -/

theorem Bdd.sub_shift {B : ℤ} {c c' : ℕ → ℤ} (hc : Bdd B c) (hc' : Bdd B c') (k : ℕ) :
    Bdd (2 * B) fun i => c (i + k) - c' (i + k) := fun i => by
  have h1 := hc (i + k)
  have h2 := hc' (i + k)
  calc |c (i + k) - c' (i + k)| ≤ |c (i + k)| + |c' (i + k)| := abs_sub _ _
    _ ≤ 2 * B := by linarith

theorem val_sub_shift {B : ℤ} {c c' : ℕ → ℤ} (hc : Bdd B c) (hc' : Bdd B c') {k : ℕ}
    (h : ∀ i < k, c i = c' i) {z : ℂ} (hz : ‖z‖ < 1) :
    val c z - val c' z = z ^ k * val (fun i => c (i + k) - c' (i + k)) z := by
  unfold val
  have h1 := summable_val hc hz
  have h2 := summable_val hc' hz
  rw [← h1.tsum_sub h2, ← (h1.sub h2).sum_add_tsum_nat_add k, Finset.sum_eq_zero, zero_add,
    ← tsum_mul_left]
  · refine tsum_congr fun i => ?_
    push_cast
    ring
  · intro i hi
    rw [h i (Finset.mem_range.1 hi)]
    ring

theorem dval_sub_shift {B : ℤ} {c c' : ℕ → ℤ} (hc : Bdd B c) (hc' : Bdd B c') {k : ℕ}
    (h : ∀ i < k, c i = c' i) {z : ℂ} (hz : ‖z‖ < 1) :
    dval c z - dval c' z = conj z ^ k * dval (fun i => c (i + k) - c' (i + k)) z +
      dd z k * val (fun i => c (i + k) - c' (i + k)) z := by
  unfold val dval
  have h1 := summable_dval hc hz
  have h2 := summable_dval hc' hz
  have hb := hc.sub_shift hc' k
  rw [← h1.tsum_sub h2, ← (h1.sub h2).sum_add_tsum_nat_add k, Finset.sum_eq_zero, zero_add,
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_dval hb hz).mul_left _).tsum_add ((summable_val hb hz).mul_left _)]
  · refine tsum_congr fun i => ?_
    rw [dd_add]
    push_cast
    ring
  · intro i hi
    rw [h i (Finset.mem_range.1 hi)]
    ring

/-- If two sequences share a qualifying zero, it is one of their difference after the common
initial block. -/
theorem Q.sub_shift {B : ℤ} {c c' : ℕ → ℤ} (hc : Bdd B c) (hc' : Bdd B c') {k : ℕ}
    (h : ∀ i < k, c i = c' i) {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (h1 : Q c z) (h2 : Q c' z) :
    Q (fun i => c (i + k) - c' (i + k)) z := by
  have e1 := val_sub_shift hc hc' h hz
  have e2 := dval_sub_shift hc hc' h hz
  rw [h1.1, h2.1, sub_zero] at e1
  rw [h1.2, h2.2, sub_zero] at e2
  have h3 : val (fun i => c (i + k) - c' (i + k)) z = 0 :=
    (mul_eq_zero.1 e1.symm).resolve_left (pow_ne_zero _ hz0)
  refine ⟨h3, ?_⟩
  rw [h3, mul_zero, add_zero] at e2
  exact (mul_eq_zero.1 e2.symm).resolve_left (pow_ne_zero _ (by simpa using hz0))

/-! ### Continuity and compactness -/

theorem continuous_dd (n : ℕ) : Continuous fun z : ℂ => dd z n := by
  induction n with
  | zero => simpa [dd] using continuous_const
  | succ n ih => exact (Complex.continuous_conj.mul ih).add (continuous_id.pow n)

theorem continuous_sd (n : ℕ) : Continuous fun p : ℂ × ℂ => sd p.1 p.2 n := by
  induction n with
  | zero => simpa [sd] using continuous_const
  | succ n ih => exact (continuous_fst.mul ih).add ((continuous_dd n).comp continuous_snd)

theorem continuous_coeff (n : ℕ) : Continuous fun c : ℕ → ℤ => ((c n : ℤ) : ℂ) :=
  (continuous_of_discreteTopology (f := fun k : ℤ => (k : ℂ))).comp (continuous_apply n)

theorem continuousOn_val (B : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun p : ℂ × (ℕ → ℤ) => val p.2 p.1) {p | ‖p.1‖ ≤ r ∧ Bdd B p.2} := by
  refine continuousOn_tsum (u := fun n => (B : ℝ) * r ^ n) (fun n => ?_) (summable_u0 _ hr0 hr1) ?_
  · exact (((continuous_coeff n).comp continuous_snd).mul (continuous_fst.pow n)).continuousOn
  · rintro n ⟨z, c⟩ ⟨hz, hc⟩
    exact norm_term hc n (by rw [norm_pow]; gcongr)

theorem continuousOn_dval (B : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun p : ℂ × (ℕ → ℤ) => dval p.2 p.1) {p | ‖p.1‖ ≤ r ∧ Bdd B p.2} := by
  refine continuousOn_tsum (u := fun n : ℕ => (B : ℝ) * (n * r ^ n / r)) (fun n => ?_)
    (summable_u1 _ hr0 hr1) ?_
  · exact (((continuous_coeff n).comp continuous_snd).mul
      ((continuous_dd n).comp continuous_fst)).continuousOn
  · rintro n ⟨z, c⟩ ⟨hz, hc⟩
    exact norm_term hc n (norm_dd_le hr0 hz n)

theorem continuousOn_sval (B : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun p : (ℂ × ℂ) × (ℕ → ℤ) => sval p.2 p.1.1 p.1.2)
      {p | (‖p.1.1‖ ≤ r ∧ ‖p.1.2‖ ≤ r) ∧ Bdd B p.2} := by
  refine continuousOn_tsum (u := fun n : ℕ => (B : ℝ) * (n ^ 2 * r ^ n / r ^ 2)) (fun n => ?_)
    (summable_u2 _ hr0 hr1) ?_
  · exact (((continuous_coeff n).comp continuous_snd).mul
      ((continuous_sd n).comp continuous_fst)).continuousOn
  · rintro n ⟨⟨s, z⟩, c⟩ ⟨⟨hs, hz⟩, hc⟩
    exact norm_term hc n (norm_sd_le hr0 hs hz n)

section Tendsto

variable {α : Type*} {l : Filter α} {B : ℤ} {c₀ : ℕ → ℤ} {g : α → ℕ → ℤ}

theorem tendsto_val {f : α → ℂ} {z₀ : ℂ} (hz : ‖z₀‖ < 1) (hB : Bdd B c₀) (hf : Tendsto f l (𝓝 z₀))
    (hg : Tendsto g l (𝓝 c₀)) (hb : ∀ᶠ a in l, Bdd B (g a)) :
    Tendsto (fun a => val (g a) (f a)) l (𝓝 (val c₀ z₀)) := by
  obtain ⟨r, h1, h2⟩ := exists_between hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) h1
  have hc := continuousOn_val B hr h2 (z₀, c₀) ⟨h1.le, hB⟩
  refine hc.tendsto.comp (x := l) (f := fun a => (f a, g a))
    (tendsto_nhdsWithin_iff.2 ⟨hf.prodMk_nhds hg, ?_⟩)
  filter_upwards [hb, (hf.norm).eventually (gt_mem_nhds h1)] with a ha hra
  exact ⟨hra.le, ha⟩

theorem tendsto_dval {f : α → ℂ} {z₀ : ℂ} (hz : ‖z₀‖ < 1) (hB : Bdd B c₀) (hf : Tendsto f l (𝓝 z₀))
    (hg : Tendsto g l (𝓝 c₀)) (hb : ∀ᶠ a in l, Bdd B (g a)) :
    Tendsto (fun a => dval (g a) (f a)) l (𝓝 (dval c₀ z₀)) := by
  obtain ⟨r, h1, h2⟩ := exists_between hz
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) h1
  have hc := continuousOn_dval B hr h2 (z₀, c₀) ⟨h1.le, hB⟩
  refine hc.tendsto.comp (x := l) (f := fun a => (f a, g a))
    (tendsto_nhdsWithin_iff.2 ⟨hf.prodMk_nhds hg, ?_⟩)
  filter_upwards [hb, (hf.norm).eventually (gt_mem_nhds h1)] with a ha hra
  exact ⟨hra.le, ha⟩

theorem tendsto_sval {f₁ f₂ : α → ℂ} {s₀ z₀ : ℂ} (hs : ‖s₀‖ < 1) (hz : ‖z₀‖ < 1) (hB : Bdd B c₀)
    (hf₁ : Tendsto f₁ l (𝓝 s₀)) (hf₂ : Tendsto f₂ l (𝓝 z₀))
    (hg : Tendsto g l (𝓝 c₀)) (hb : ∀ᶠ a in l, Bdd B (g a)) :
    Tendsto (fun a => sval (g a) (f₁ a) (f₂ a)) l (𝓝 (sval c₀ s₀ z₀)) := by
  obtain ⟨r, h1, h2⟩ := exists_between (max_lt hs hz)
  have hr : 0 < r := lt_of_le_of_lt (le_trans (norm_nonneg _) (le_max_left _ _)) h1
  have h3 := lt_of_le_of_lt (le_max_left _ _) h1
  have h4 := lt_of_le_of_lt (le_max_right _ _) h1
  have hc := continuousOn_sval B hr h2 ((s₀, z₀), c₀) ⟨⟨h3.le, h4.le⟩, hB⟩
  refine hc.tendsto.comp (x := l) (f := fun a => ((f₁ a, f₂ a), g a))
    (tendsto_nhdsWithin_iff.2 ⟨(hf₁.prodMk_nhds hf₂).prodMk_nhds hg, ?_⟩)
  filter_upwards [hb, (hf₁.norm).eventually (gt_mem_nhds h3), (hf₂.norm).eventually (gt_mem_nhds h4)]
    with a ha h5 h6
  exact ⟨⟨h5.le, h6.le⟩, ha⟩

end Tendsto

theorem isClosed_coord (n : ℕ) (S : Set ℤ) : IsClosed {c : ℕ → ℤ | c n ∈ S} :=
  (isClosed_discrete S).preimage (continuous_apply n)

theorem isOpen_coord (n : ℕ) (S : Set ℤ) : IsOpen {c : ℕ → ℤ | c n ∈ S} :=
  (isOpen_discrete S).preimage (continuous_apply n)

theorem isCompact_bdd (B : ℤ) : IsCompact {c : ℕ → ℤ | Bdd B c} := by
  have h := isCompact_univ_pi (ι := ℕ) (X := fun _ => ℤ) (s := fun _ => Icc (-B) B)
    fun _ => (Set.finite_Icc _ _).isCompact
  convert h using 1
  ext c
  change (∀ n, |c n| ≤ B) ↔ _
  simp only [abs_le, Set.mem_univ_pi, mem_Icc]

end

end Pronic.Cascade
