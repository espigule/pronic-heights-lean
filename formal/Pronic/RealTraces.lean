import Pronic.Dichotomy

/-!
# Real double zeros at the heights `h ≥ 5`

`theoremD_large`: for every nonpronic `h ≥ 5`, the set `𝒟_h` of real double zeros in `(0,1)`, its
complement `(0,1) ∖ 𝒟_h` and the diagonal set `Δ_h` have infinitely many connected components. They
accumulate at the double zero of the live reference that is used for the core `𝒞_h`
(`LiveAt.accumulateR`).

The new step is the completion lemma `Ref.exists_double`: if a block departs from the reference `a`
and has an admissible completion that is positive near `t`, then it also has one that is nonnegative
near `t` and has a double zero `x ≠ t` there. The proof takes the lexicographically smallest completion
with infinitely many digits less than `h`. The relatively clopen pieces of `Pronic.Components` then
separate these double zeros from the rest of `𝒟_h`. `Pronic/ActiveTraces.lean` shows that they are
limits of nonreal roots.

The heights `1`, `3` and `4` need another method (`Gaps/`); `theoremD_of` derives the statement at all
nonpronic heights from these three cases.
-/

open Filter Topology Set

namespace Pronic.Cascade

noncomputable section

variable {m : ℤ} {a : ℕ → ℤ} {t ρ ε : ℝ} {H : ℕ}

/-! ### Bounds for series with bounded digits -/

theorem hasSum_pow_succ {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasSum (fun i : ℕ => t ^ (i + 1)) (t / (1 - t)) := by
  have := (hasSum_geometric_of_lt_one h0.le h1).mul_left t
  simpa only [← pow_succ', ← div_eq_mul_inv] using this

theorem rval_le {B : ℤ} {E : ℕ → ℤ} (hE : Bdd B E) {l : ℝ} (hl : ∀ i, (E (i + 1) : ℝ) ≤ l) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) : rval E t ≤ E 0 + l * (t / (1 - t)) := by
  rw [rval_cons hE h0 h1]
  have h2 := (summable_nat_add_iff 1).2 (summable_rval hE h0 h1)
  have := hasSum_le (fun i => mul_le_mul_of_nonneg_right (hl i) (pow_nonneg h0.le (i + 1)))
    h2.hasSum ((hasSum_pow_succ h0 h1).mul_left l)
  linarith

theorem le_rval {B : ℤ} {E : ℕ → ℤ} (hE : Bdd B E) {l : ℝ} (hl : ∀ i, l ≤ (E (i + 1) : ℝ)) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) : E 0 + l * (t / (1 - t)) ≤ rval E t := by
  rw [rval_cons hE h0 h1]
  have h2 := (summable_nat_add_iff 1).2 (summable_rval hE h0 h1)
  have := hasSum_le (fun i => mul_le_mul_of_nonneg_right (hl i) (pow_nonneg h0.le (i + 1)))
    ((hasSum_pow_succ h0 h1).mul_left l) h2.hasSum
  linarith

/-- The double zero of a reference at height `H` satisfies `H t > 1`. -/
theorem Ref.one_lt_mul (R : Ref H m a t) : 1 < (H : ℝ) * t := by
  have h0 := R.t0
  have h1 := R.t1
  have hb : Bdd H fun i => a (i + 1) := fun i => R.bdd (i + 1)
  have h2 : rval a t = 1 + t * rval (fun i => a (i + 1)) t := by
    rw [rval_cons R.bdd h0 h1, R.a0]
    unfold rval
    rw [← tsum_mul_left]
    push_cast
    congr 1
    refine tsum_congr fun i => ?_
    ring
  have h3 := le_rval hb (l := 1) (fun i => by
    exact_mod_cast R.m1.trans (R.dig (i + 1 + 1) (by omega)).1) h0 h1
  have h4 : -(H : ℝ) ≤ a (0 + 1) := by exact_mod_cast (abs_le.1 (R.bdd (0 + 1))).1
  have h5 : 0 < t / (1 - t) := div_pos h0 (by linarith)
  rw [R.zero] at h2
  have h6 : t * (-(H : ℝ) + t / (1 - t)) ≤ t * rval (fun i => a (i + 1)) t :=
    mul_le_mul_of_nonneg_left (by linarith) h0.le
  nlinarith [mul_pos h0 h5]

/-- Lowering a digit by one decreases the value at `1/(4H+4)`, whatever the later digits are. -/
theorem rval_lt_of_lower {f g : ℕ → ℤ} (hf : Bdd H f) (hg : Bdd H g) {j : ℕ}
    (h : ∀ i < j, g i = f i) (hj : g j = f j - 1) :
    rval g (1 / (4 * (H : ℝ) + 4)) < rval f (1 / (4 * (H : ℝ) + 4)) := by
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  set r : ℝ := 1 / (4 * (H : ℝ) + 4) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  have h1 := rval_sub_shift hg hf h hr0 hr1
  have h2 := rval_le (hg.sub_shift hf j) (l := 2 * H) (fun i => by
    have := (abs_le.1 (hg.sub_shift hf j (i + 1))).2
    exact_mod_cast this) hr0 hr1
  have h3 : r / (1 - r) = 1 / (4 * (H : ℝ) + 3) := by
    have e : 1 - r = (4 * (H : ℝ) + 3) / (4 * H + 4) := by rw [hr]; field_simp; ring
    rw [e, hr]
    field_simp
  have h4 : ((g (0 + j) - f (0 + j) : ℤ) : ℝ) = -1 := by rw [zero_add, hj]; push_cast; ring
  have h5 : 2 * (H : ℝ) * (1 / (4 * (H : ℝ) + 3)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  rw [h3, h4] at h2
  have h6 : r ^ j * rval (fun i => g (i + j) - f (i + j)) r < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-! ### The smallest nonnegative completion of a block -/

theorem continuousOn_rval (B : ℤ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ContinuousOn (fun f : ℕ → ℤ => rval f s) {f | Bdd B f} := by
  have hn : ‖(s : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  simp only [rval_eq_re]
  intro f hf
  refine (Complex.continuous_re.tendsto _).comp (tendsto_val hn hf tendsto_const_nhds
    (nhdsWithin_le_nhds : 𝓝[{E | Bdd B E}] f ≤ 𝓝 f) ?_)
  exact self_mem_nhdsWithin

/-- The admissible series that begin with `c 0, …, c k`, are nonnegative on `[t - ε, t + ε]`, and have
a digit less than `H` wherever `c` has one beyond `k`. -/
def Completions (H : ℕ) (c : ℕ → ℤ) (k : ℕ) (t ε : ℝ) : Set (ℕ → ℤ) :=
  {f | Bdd H f ∧ (∀ i ≤ k, f i = c i) ∧ (∀ i, k < i → c i < H → f i < H) ∧
    ∀ s : ℝ, |s - t| ≤ ε → 0 ≤ rval f s}

theorem isCompact_completions (c : ℕ → ℤ) (k : ℕ) (hI : ∀ s : ℝ, |s - t| ≤ ε → 0 < s ∧ s < 1) :
    IsCompact (Completions H c k t ε) := by
  have e : Completions H c k t ε = {f | Bdd H f} ∩ ((⋂ i, ⋂ (_ : i ≤ k), {f | f i = c i}) ∩
      ((⋂ i, ⋂ (_ : k < i), ⋂ (_ : c i < H), {f : ℕ → ℤ | f i ∈ Iio (H : ℤ)}) ∩
      ⋂ s : ℝ, ⋂ (_ : |s - t| ≤ ε), ({f | Bdd H f} ∩ (fun f => rval f s) ⁻¹' Ici 0))) := by
    ext f
    change (Bdd H f ∧ (∀ i ≤ k, f i = c i) ∧ (∀ i, k < i → c i < H → f i < H) ∧
      ∀ s : ℝ, |s - t| ≤ ε → 0 ≤ rval f s) ↔ _
    simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_Ici]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun s hs => ⟨h1, h4 s hs⟩⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun s hs => (h4 s hs).2⟩⟩
  rw [e]
  refine (isCompact_bdd _).inter_right (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_coord i _
  · exact isClosed_iInter fun s => isClosed_iInter fun hs =>
      (continuousOn_rval H (hI s hs).1 (hI s hs).2).preimage_isClosed_of_isClosed
        (isCompact_bdd _).isClosed isClosed_Ici

/-- A series that is positive on the interval can be changed far out so that infinitely many of its
digits are less than `H`. -/
theorem exists_loose (hH : 1 ≤ H) {c : ℕ → ℤ} (hc : Bdd H c) (k : ℕ)
    (hI : ∀ s : ℝ, |s - t| ≤ ε → 0 < s ∧ s < 1) (hpos : ∀ s : ℝ, |s - t| ≤ ε → 0 < rval c s) :
    ∃ b : ℕ → ℤ, Bdd H b ∧ (∀ i ≤ k, b i = c i) ∧ (∀ n, ∃ j, n ≤ j ∧ b j < H) ∧
      ∀ s : ℝ, |s - t| ≤ ε → 0 < rval b s := by
  have hmem : ∀ s ∈ Metric.closedBall t ε, |s - t| ≤ ε := fun s hs => by
    rwa [Metric.mem_closedBall, Real.dist_eq] at hs
  obtain ⟨n, hn⟩ := exists_cylinder (eventually_rval_pos hc (isCompact_closedBall t ε)
    (fun s hs => hI s (hmem s hs)) (fun s hs => hpos s (hmem s hs)))
  have hH' : (1 : ℤ) ≤ H := by exact_mod_cast hH
  set b : ℕ → ℤ := fun i => if i < max n (k + 1) then c i else (H : ℤ) - 1 with hb
  have b1 : ∀ i, i < max n (k + 1) → b i = c i := fun i hi => by
    change (if i < max n (k + 1) then c i else (H : ℤ) - 1) = c i
    split_ifs
    rfl
  have b2 : ∀ i, max n (k + 1) ≤ i → b i = (H : ℤ) - 1 := fun i hi => by
    change (if i < max n (k + 1) then c i else (H : ℤ) - 1) = _
    split_ifs <;> first | rfl | exact absurd ‹_› (not_lt.2 hi)
  have hbB : Bdd H b := fun i => by
    rcases lt_or_ge i (max n (k + 1)) with h | h
    · rw [b1 i h]; exact hc i
    · rw [b2 i h, abs_le]; constructor <;> omega
  refine ⟨b, hbB, fun i hi => b1 i (lt_max_of_lt_right (by omega)), fun l => ?_, fun s hs => ?_⟩
  · refine ⟨max l (max n (k + 1)), le_max_left _ _, ?_⟩
    rw [b2 _ (le_max_right _ _)]
    omega
  · exact hn b (fun i hi => b1 i (lt_max_of_lt_left hi)) hbB s
      (by rwa [Metric.mem_closedBall, Real.dist_eq])

/-- The completion lemma for a block with infinitely many digits less than `H`. -/
theorem Ref.exists_double_aux (R : Ref H m a t) (P : Radius H m t ρ) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hεt : ε ≤ t / 2) : ∃ n, ∀ k, n ≤ k → ∀ c : ℕ → ℤ, Bdd H c → (∀ i < k, c i = a i) → c k ≠ a k →
      c k ≤ a k + 1 → (∀ n, ∃ j, n ≤ j ∧ c j < H) → (∀ s : ℝ, |s - t| ≤ ε → 0 < rval c s) →
      ∃ f : ℕ → ℤ, Bdd H f ∧ (∀ i ≤ k, f i = c i) ∧ (∀ n, ∃ j, n ≤ j ∧ -(H : ℤ) < f j) ∧
        (∀ n, ∃ j, n ≤ j ∧ f j < H) ∧ ∃ x : ℝ, |x - t| < ε ∧ x ≠ t ∧ Q f x := by
  have hHt := R.one_lt_mul
  have ht0 := R.t0
  have ht1 := R.t1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast R.m1
  have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
  have hHr : (0 : ℝ) < H := by
    by_contra h
    nlinarith [not_lt.1 h]
  have hH1 : (1 : ℤ) ≤ H := by
    have : (0 : ℤ) < H := by exact_mod_cast hHr
    omega
  have hI : ∀ s : ℝ, |s - t| ≤ ε → 0 < s ∧ s < 1 := fun s hs => P.real (hs.trans hερ)
  have hend : ∀ s ∈ ({t - ε, t + ε} : Set ℝ), |s - t| = ε := by
    rintro s (rfl | rfl)
    · rw [show t - ε - t = -ε by ring, abs_neg, abs_of_pos hε]
    · rw [add_sub_cancel_left, abs_of_pos hε]
  obtain ⟨n₁, hn₁⟩ := exists_cylinder (eventually_rval_pos R.bdd
    (Set.toFinite ({t - ε, t + ε} : Set ℝ)).isCompact (fun s hs => hI s (hend s hs).le)
    (fun s hs => P.rval_pos R.bdd R.a0_pos (z := (t : ℂ)) (by simpa using P.pos.le) R.qual
      ((hend s hs).le.trans hερ) (by
        intro h
        have h' : s = t := by exact_mod_cast h
        have := hend s hs
        rw [h', sub_self, abs_zero] at this
        exact hε.ne this)))
  refine ⟨max n₁ 2, fun k hk c hc hck hne hle hinf hpos => ?_⟩
  have hk1 : n₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hr0 : (0 : ℝ) < 1 / (4 * (H : ℝ) + 4) := by positivity
  have hr1 : 1 / (4 * (H : ℝ) + 4) < 1 := by rw [div_lt_one (by positivity)]; linarith
  -- the lexicographically smallest completion
  obtain ⟨f, ⟨hfB, hfc, hfl, hf0⟩, hmin⟩ := (isCompact_completions (H := H) c k hI).exists_isMinOn
    ⟨c, hc, fun _ _ => rfl, fun _ _ h => h, fun s hs => (hpos s hs).le⟩
    ((continuousOn_rval H hr0 hr1).mono fun f hf => hf.1)
  have hmin' : ∀ g : ℕ → ℤ, Bdd H g → (∀ i ≤ k, g i = c i) → (∀ i, k < i → c i < H → g i < H) →
      ∀ j, (∀ i < j, g i = f i) → g j = f j - 1 → ∃ s : ℝ, |s - t| ≤ ε ∧ rval g s < 0 := by
    intro g hg hgc hgl j hj1 hj2
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact absurd (hmin (show g ∈ Completions H c k t ε from ⟨hg, hgc, hgl, hcon⟩))
      (not_le.2 (rval_lt_of_lower hfB hg hj1 hj2))
  -- infinitely many of its digits are less than `H`
  have hloose : ∀ n, ∃ j, n ≤ j ∧ f j < H := fun n => by
    obtain ⟨j, hj, hj'⟩ := hinf (max n (k + 1))
    exact ⟨j, (le_max_left _ _).trans hj, hfl j (lt_of_lt_of_le (by omega) hj) hj'⟩
  have hfa : ∀ i < k, f i = a i := fun i hi => by rw [hfc i hi.le, hck i hi]
  -- infinitely many of its digits are larger than `-H`
  have hfree : ∀ n, ∃ j, n ≤ j ∧ -(H : ℤ) < f j := by
    by_contra hcon
    simp only [not_forall, not_exists, not_and, not_lt] at hcon
    obtain ⟨n, hn⟩ := hcon
    by_cases hex : ∃ j, k < j ∧ -(H : ℤ) < f j
    · -- lower the last one by one, and raise all later digits to `H - 1`
      obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := Set.exists_max_image {j | k < j ∧ -(H : ℤ) < f j} id
        ((Set.finite_lt_nat n).subset fun j hj => by
          by_contra h
          exact absurd (hn j (not_lt.1 h)) (not_le.2 hj.2)) hex
      have hj4 : ∀ i, j < i → f i = -(H : ℤ) := fun i hi => by
        refine le_antisymm ?_ (abs_le.1 (hfB i)).1
        by_contra h
        exact absurd (hj3 i ⟨hj1.trans hi, not_le.1 h⟩) (not_le.2 hi)
      set g : ℕ → ℤ := fun i => if i < j then f i else if i = j then f j - 1 else H - 1 with hg
      have g1 : ∀ i < j, g i = f i := fun i hi => by simp [hg, hi]
      have g2 : g j = f j - 1 := by simp [hg]
      have g3 : ∀ i, j < i → g i = H - 1 := fun i hi => by simp [hg, not_lt.2 hi.le, hi.ne']
      have hgB : Bdd H g := fun i => by
        rcases lt_trichotomy i j with h | h | h
        · rw [g1 i h]; exact hfB i
        · rw [h, g2, abs_le]
          have := (abs_le.1 (hfB j)).2
          constructor <;> omega
        · rw [g3 i h, abs_le]; constructor <;> omega
      have hgl : ∀ i, k < i → c i < H → g i < H := fun i hi hci => by
        rcases lt_trichotomy i j with h | h | h
        · rw [g1 i h]; exact hfl i hi hci
        · rw [h, g2]
          have := (abs_le.1 (hfB j)).2
          omega
        · rw [g3 i h]; omega
      obtain ⟨s, hs, hs'⟩ := hmin' g hgB (fun i hi => by rw [g1 i (by omega), hfc i hi]) hgl j g1 g2
      obtain ⟨h0, h1⟩ := hI s hs
      have h2 := rval_sub_shift hgB hfB g1 h0 h1
      have h3 := le_rval (hgB.sub_shift hfB j) (l := 2 * H - 1) (fun i => by
        rw [g3 _ (by omega), hj4 _ (by omega)]
        push_cast
        linarith) h0 h1
      have h4 : ((g (0 + j) - f (0 + j) : ℤ) : ℝ) = -1 := by rw [zero_add, g2]; push_cast; ring
      have h5 : 1 ≤ (2 * (H : ℝ) - 1) * (s / (1 - s)) := by
        have h6 : t / 2 ≤ s := by linarith [(abs_le.1 hs).1]
        rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
        nlinarith
      rw [h4] at h3
      have h7 : 0 ≤ s ^ j * rval (fun i => g (i + j) - f (i + j)) s :=
        mul_nonneg (by positivity) (by linarith)
      linarith [hf0 s hs]
    · -- otherwise it is negative at `t`
      simp only [not_exists, not_and, not_lt] at hex
      have hf4 : ∀ i, k < i → f i = -(H : ℤ) := fun i hi =>
        le_antisymm (hex i hi) (abs_le.1 (hfB i)).1
      have h2 := rval_sub_shift hfB R.bdd hfa ht0 ht1
      have h3 := rval_le (hfB.sub_shift R.bdd k) (l := -((H : ℝ) + m)) (fun i => by
        have h4 : (m : ℝ) ≤ a (i + 1 + k) := by exact_mod_cast (R.dig (i + 1 + k) (by omega)).1
        rw [hf4 _ (by omega)]
        push_cast
        linarith) ht0 ht1
      have h4 : ((f (0 + k) - a (0 + k) : ℤ) : ℝ) ≤ 1 := by
        rw [zero_add, hfc k le_rfl]
        exact_mod_cast (by omega : c k - a k ≤ 1)
      have h5 : 1 < ((H : ℝ) + m) * (t / (1 - t)) := by
        rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
        nlinarith
      have h6 : t ^ k * rval (fun i => f (i + k) - a (i + k)) t < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      have h7 := hf0 t (by simpa using hε.le)
      rw [R.zero] at h2
      linarith
  -- it has a zero in the interval
  obtain ⟨x, hx, hx0⟩ : ∃ x : ℝ, |x - t| ≤ ε ∧ rval f x = 0 := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hmem : ∀ s ∈ Metric.closedBall t ε, |s - t| ≤ ε := fun s hs => by
      rwa [Metric.mem_closedBall, Real.dist_eq] at hs
    obtain ⟨n, hn⟩ := exists_cylinder (eventually_rval_pos hfB (isCompact_closedBall t ε)
      (fun s hs => hI s (hmem s hs))
      (fun s hs => lt_of_le_of_ne (hf0 s (hmem s hs)) (Ne.symm (hcon s (hmem s hs)))))
    obtain ⟨j, hj, hj'⟩ := hfree (max n (k + 1))
    have hj1 : n ≤ j := (le_max_left _ _).trans hj
    have hj2 : k + 1 ≤ j := (le_max_right _ _).trans hj
    have hgB : Bdd H (Function.update f j (f j - 1)) := fun i => by
      by_cases h : i = j
      · rw [h, Function.update_self, abs_le]
        have := (abs_le.1 (hfB j)).2
        constructor <;> omega
      · rw [Function.update_of_ne h]; exact hfB i
    have hg1 : ∀ i < j, Function.update f j (f j - 1) i = f i := fun i hi =>
      Function.update_of_ne hi.ne _ _
    have hgl : ∀ i, k < i → c i < H → Function.update f j (f j - 1) i < H := fun i hi hci => by
      by_cases h : i = j
      · rw [h, Function.update_self]
        have := (abs_le.1 (hfB j)).2
        omega
      · rw [Function.update_of_ne h]; exact hfl i hi hci
    obtain ⟨s, hs, hs'⟩ := hmin' _ hgB (fun i hi => by rw [hg1 i (by omega), hfc i hi]) hgl j hg1
      (Function.update_self _ _ _)
    exact absurd (hn _ (fun i hi => hg1 i (by omega)) hgB s
      (by rwa [Metric.mem_closedBall, Real.dist_eq])) (not_lt.2 hs'.le)
  -- the zero is not an endpoint
  have hx' : |x - t| < ε := by
    refine lt_of_le_of_ne hx fun h => ?_
    have h1 : x ∈ ({t - ε, t + ε} : Set ℝ) := by
      rcases abs_eq hε.le |>.1 h with h | h
      · exact Or.inr (show x = t + ε by linarith)
      · exact Or.inl (by linarith)
    have := hn₁ f (fun i hi => hfa i (by omega)) hfB x h1
    linarith
  obtain ⟨h0, h1⟩ := hI x hx
  have hder : rder f x = 0 := rder_eq_zero hfB h0 h1 hx0 (by
    have : Metric.ball t ε ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by
      rwa [Metric.mem_ball, Real.dist_eq])
    filter_upwards [this] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact hf0 s hs.le)
  have hQ : Q f x := (Q_ofReal h0.ne').2 ⟨hx0, hder⟩
  refine ⟨f, hfB, hfc, hfree, hloose, x, hx', fun h => ?_, hQ⟩
  rw [h] at hQ
  have := R.unique hfB (by rw [hfa 0 (by omega)]; exact R.a0_pos) hQ
  exact hne (by rw [← hfc k le_rfl, this])

/-- **Completion lemma.** Near the reference, a block that departs from it, by a digit that is at most
one larger, and has a completion that is positive on `[t - ε, t + ε]` also has a completion that is
nonnegative there and has a double zero `x ≠ t`. Infinitely many of its digits are larger than `-H`,
and infinitely many are less than `H`. -/
theorem Ref.exists_double (R : Ref H m a t) (P : Radius H m t ρ) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hεt : ε ≤ t / 2) : ∃ n, ∀ k, n ≤ k → ∀ c : ℕ → ℤ, Bdd H c → (∀ i < k, c i = a i) → c k ≠ a k →
      c k ≤ a k + 1 → (∀ s : ℝ, |s - t| ≤ ε → 0 < rval c s) →
      ∃ f : ℕ → ℤ, Bdd H f ∧ (∀ i ≤ k, f i = c i) ∧ (∀ n, ∃ j, n ≤ j ∧ -(H : ℤ) < f j) ∧
        (∀ n, ∃ j, n ≤ j ∧ f j < H) ∧ ∃ x : ℝ, |x - t| < ε ∧ x ≠ t ∧ Q f x := by
  obtain ⟨n, hn⟩ := R.exists_double_aux P hε hερ hεt
  have hH1 : 1 ≤ H := by
    by_contra h
    have h1 := R.one_lt_mul
    have h2 : H = 0 := by omega
    rw [h2] at h1
    norm_num at h1
  refine ⟨n, fun k hk c hc hck hne hle hpos => ?_⟩
  obtain ⟨b, hb, hbc, hinf, hbpos⟩ :=
    exists_loose hH1 hc k (fun s hs => P.real (hs.trans hερ)) hpos
  obtain ⟨f, h1, h2, h3⟩ := hn k hk b hb (fun i hi => by rw [hbc i hi.le, hck i hi])
    (by rw [hbc k le_rfl]; exact hne) (by rw [hbc k le_rfl]; exact hle) hinf hbpos
  exact ⟨f, h1, fun i hi => by rw [h2 i hi, hbc i hi], h3⟩

/-! ### The sets `𝒟_h` and `Δ_h` -/

/-- The coefficient sequence `1, b 0, b 1, …`. -/
def cons1 (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => b n

theorem bdd_cons1 (hH : 1 ≤ H) {b : ℕ → ℤ} (hb : Spec.Admissible H b) : Bdd H (cons1 b) := fun n => by
  cases n with
  | zero => simpa [cons1] using hH
  | succ n => exact hb n

theorem series_eq {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) (h0 : c 0 = 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Spec.series (fun k => c (k + 1)) w = val c w := by
  unfold Spec.series val
  rw [(summable_val hc hw).tsum_eq_zero_add]
  simp [h0]

/-- The complex derivative of a series at a real point. -/
theorem hasDerivAt_val {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (val c) ((rder c x / x : ℝ) : ℂ) (x : ℂ) := by
  obtain ⟨r, hr1, hr2⟩ := exists_between h1
  have hd : DifferentiableAt ℂ (val c) x := by
    refine (differentiableOn_val hc (by linarith) hr2).differentiableAt
      (Metric.isOpen_ball.mem_nhds ?_)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact hr1
  have h2 := hd.hasDerivAt.comp_ofReal
  have h3 := (hasDerivAt_rval hc h0 h1).ofReal_comp
  have h4 : (fun y : ℝ => val c (y : ℂ)) = fun y : ℝ => (rval c y : ℂ) := funext (val_ofReal c)
  rw [h4] at h2
  rw [← h2.unique h3]
  exact hd.hasDerivAt

/-- Real double zeros, in terms of the series and its derivative, and in terms of `Q`. -/
theorem double_iff_Q {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) (hc0 : c 0 = 1) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 1) : (Spec.series (fun k => c (k + 1)) x = 0 ∧
      HasDerivAt (Spec.series fun k => c (k + 1)) 0 (x : ℂ)) ↔ Q c x := by
  have hn : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have he : Spec.series (fun k => c (k + 1)) =ᶠ[𝓝 (x : ℂ)] val c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)] with w hw
    exact series_eq hc hc0 (mem_ball_zero_iff.1 hw)
  have hd := hasDerivAt_val hc h0 h1
  rw [Q_ofReal h0.ne', series_eq hc hc0 hn, val_ofReal, Complex.ofReal_eq_zero]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := (h.congr_of_eventuallyEq he.symm).unique hd
    have h3 : rder c x / x = 0 := by exact_mod_cast h2.symm
    rcases div_eq_zero_iff.1 h3 with h | h
    · exact h
    · exact absurd h h0.ne'
  · rw [h, zero_div, Complex.ofReal_zero] at hd
    exact hd.congr_of_eventuallyEq he

/-- `𝒟_h` consists of the real qualifying zeros in `(0,1)`. -/
theorem mem_D_iff (hH : 1 ≤ H) {x : ℝ} :
    x ∈ Spec.D H ↔ 0 < x ∧ x < 1 ∧ ∃ c : ℕ → ℤ, Bdd H c ∧ c 0 = 1 ∧ Q c x := by
  constructor
  · rintro ⟨h0, h1, b, hb, h2, h3⟩
    exact ⟨h0, h1, cons1 b, bdd_cons1 hH hb, rfl,
      (double_iff_Q (bdd_cons1 hH hb) rfl h0 h1).1 ⟨h2, h3⟩⟩
  · rintro ⟨h0, h1, c, hc, hc0, hQ⟩
    exact ⟨h0, h1, fun k => c (k + 1), fun k => hc _, (double_iff_Q hc hc0 h0 h1).2 hQ⟩

/-- A double zero of a series with infinitely many digits larger than `-H` belongs to `Δ_h`: lowering
a far digit splits it into two real zeros. -/
theorem Radius.mem_Delta (P : Radius H m t ρ) {f : ℕ → ℤ} (hfB : Bdd H f) (hf0 : f 0 = 1)
    (hfree : ∀ n, ∃ j, n ≤ j ∧ -(H : ℤ) < f j) {x : ℝ} (hx : |x - t| < ρ) (hQ : Q f x) :
    x ∈ Spec.Delta H := by
  obtain ⟨h0, h1⟩ := P.real hx.le
  refine ⟨by linarith, h1, ?_⟩
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨η, hη0, hηδ, hηρ⟩ : ∃ η : ℝ, 0 < η ∧ η < δ ∧ |x - t| + η ≤ ρ :=
    ⟨min (δ / 2) (ρ - |x - t|), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), by linarith [min_le_right (δ / 2) (ρ - |x - t|)]⟩
  have hsρ : ∀ s : ℝ, |s - x| ≤ η → |s - t| ≤ ρ := fun s hs => by
    have := abs_sub_le s x t
    linarith
  have hends : ∀ s ∈ ({x - η, x + η} : Set ℝ), |s - x| = η := by
    rintro s (rfl | rfl)
    · rw [show x - η - x = -η by ring, abs_neg, abs_of_pos hη0]
    · rw [add_sub_cancel_left, abs_of_pos hη0]
  have hxz : ‖(x : ℂ) - t‖ ≤ ρ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx.le
  obtain ⟨n, hn⟩ := exists_cylinder (eventually_rval_pos hfB
    (Set.toFinite ({x - η, x + η} : Set ℝ)).isCompact
    (fun s hs => P.real (hsρ s (hends s hs).le))
    (fun s hs => P.rval_pos hfB (by rw [hf0]) hxz hQ (hsρ s (hends s hs).le) (by
      intro h
      have h' : s = x := by exact_mod_cast h
      have := hends s hs
      rw [h', sub_self, abs_zero] at this
      exact hη0.ne this)))
  obtain ⟨j, hj, hj'⟩ := hfree (max n 1)
  have hj1 : n ≤ j := (le_max_left _ _).trans hj
  have hj2 : 1 ≤ j := (le_max_right _ _).trans hj
  set g : ℕ → ℤ := Function.update f j (f j - 1) with hg
  have g1 : ∀ i, i ≠ j → g i = f i := fun i hi => Function.update_of_ne hi _ _
  have g2 : g j = f j - 1 := Function.update_self _ _ _
  have hgB : Bdd H g := fun i => by
    by_cases h : i = j
    · rw [h, g2, abs_le]
      have := (abs_le.1 (hfB j)).2
      constructor <;> omega
    · rw [g1 i h]; exact hfB i
  have hg0 : g 0 = 1 := by rw [g1 0 (by omega), hf0]
  have hgx : rval g x < 0 := by
    have h3 := rval_sub_shift hgB hfB (k := j) (fun i hi => g1 i hi.ne) h0 h1
    have h5 : rval (fun i => g (i + j) - f (i + j)) x = -1 := by
      rw [rval_cons (hgB.sub_shift hfB j) h0 h1]
      have e2 : ∀ i : ℕ, ((g (i + 1 + j) - f (i + 1 + j) : ℤ) : ℝ) * x ^ (i + 1) = 0 := fun i => by
        rw [g1 _ (by omega)]; simp
      simp only [e2, tsum_zero, add_zero, zero_add, g2]
      push_cast; ring
    rw [h5, ((Q_ofReal h0.ne').1 hQ).1] at h3
    have := pow_pos h0 j
    linarith
  have hgp := hn g (fun i hi => g1 i (by omega)) hgB
  have hcont : ContinuousOn (rval g) (Icc (x - η) (x + η)) := fun s hs => by
    obtain ⟨h2, h3⟩ := P.real (hsρ s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    exact (hasDerivAt_rval hgB h2 h3).continuousAt.continuousWithinAt
  obtain ⟨y₁, hy₁, e₁⟩ := intermediate_value_Icc' (by linarith : x - η ≤ x)
    (hcont.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨hgx.le, (hgp _ (Or.inl rfl)).le⟩
  obtain ⟨y₂, hy₂, e₂⟩ := intermediate_value_Icc (by linarith : x ≤ x + η)
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨hgx.le, (hgp _ (Or.inr rfl)).le⟩
  have n1 : y₁ < x := lt_of_le_of_ne hy₁.2 (by rintro rfl; linarith)
  have n2 : x < y₂ := lt_of_le_of_ne hy₂.1 (by rintro rfl; linarith)
  obtain ⟨p1, p2⟩ := P.real (hsρ y₁ (abs_le.2 ⟨by linarith [hy₁.1], by linarith⟩))
  obtain ⟨p3, p4⟩ := P.real (hsρ y₂ (abs_le.2 ⟨by linarith, by linarith [hy₂.2]⟩))
  have hser : ∀ y : ℝ, 0 < y → y < 1 → rval g y = 0 →
      Spec.series (fun k => g (k + 1)) (y : ℂ) = 0 := fun y h2 h3 h4 => by
    rw [series_eq hgB hg0 (by rw [Complex.norm_real, Real.norm_of_nonneg h2.le]; exact h3),
      val_ofReal, h4, Complex.ofReal_zero]
  refine ⟨(y₁, y₂), ⟨(n1.trans n2).ne, ⟨by simpa using by linarith, p2⟩,
    ⟨by simpa using by linarith, p4⟩, fun k => g (k + 1), fun k => hgB _, hser y₁ p1 p2 e₁,
    hser y₂ p3 p4 e₂⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith [hy₁.1]⟩, ⟨by linarith [hy₂.2], by linarith⟩⟩

/-- The positive points of `Δ_h` are double zeros. -/
theorem Delta_subset (hH : 1 ≤ H) {x : ℝ} (hx : x ∈ Spec.Delta H) (h0 : 0 < x) : x ∈ Spec.D H := by
  obtain ⟨-, h1, hcl⟩ := hx
  rw [Metric.mem_closure_iff] at hcl
  set κ : ℝ := min x (1 - x) with hκ
  have hκ0 : 0 < κ := lt_min h0 (by linarith)
  -- a zero and a critical point close to `x`
  have step : ∀ n : ℕ, ∃ (c : ℕ → ℤ) (y ξ : ℝ), (Bdd H c ∧ c 0 = 1) ∧ |y - x| < κ / (n + 1) ∧
      |ξ - x| < κ / (n + 1) ∧ rval c y = 0 ∧ rder c ξ = 0 := by
    intro n
    have hδ : 0 < κ / ((n : ℝ) + 1) := by positivity
    have hδκ : κ / ((n : ℝ) + 1) ≤ κ := div_le_self hκ0.le (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have hin : ∀ s : ℝ, |s - x| < κ / (n + 1) → 0 < s ∧ s < 1 := fun s hs => by
      have h2 := abs_lt.1 (hs.trans_le hδκ)
      have h3 := min_le_left x (1 - x)
      have h4 := min_le_right x (1 - x)
      constructor <;> linarith [h2.1, h2.2]
    obtain ⟨⟨y, z⟩, ⟨hne, -, -, b, hb, hy, hz⟩, hd⟩ := hcl _ hδ
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm x] at hd
    have hc := bdd_cons1 hH hb
    have hroot : ∀ s : ℝ, |s - x| < κ / (n + 1) → Spec.series b (s : ℂ) = 0 →
        rval (cons1 b) s = 0 := fun s hs h2 => by
      obtain ⟨h3, h4⟩ := hin s hs
      have h5 := series_eq hc rfl (w := (s : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg h3.le]; exact h4)
      rw [val_ofReal] at h5
      have h6 : Spec.series b (s : ℂ) = (rval (cons1 b) s : ℂ) := h5
      rw [h2] at h6
      exact_mod_cast h6.symm
    -- Rolle's theorem between two zeros
    have rolle : ∀ u v : ℝ, u < v → |u - x| < κ / (n + 1) → |v - x| < κ / (n + 1) →
        rval (cons1 b) u = 0 → rval (cons1 b) v = 0 →
        ∃ ξ : ℝ, |ξ - x| < κ / (n + 1) ∧ rder (cons1 b) ξ = 0 := by
      intro u v huv hu hv eu ev
      have hbt : ∀ s ∈ Icc u v, |s - x| < κ / (n + 1) := fun s hs => by
        rw [abs_lt] at hu hv ⊢
        constructor <;> linarith [hs.1, hs.2, hu.1, hv.2]
      have hdv : ∀ s ∈ Icc u v, HasDerivAt (rval (cons1 b)) (rder (cons1 b) s / s) s := fun s hs =>
        hasDerivAt_rval hc (hin s (hbt s hs)).1 (hin s (hbt s hs)).2
      obtain ⟨ξ, hξ, h2⟩ := exists_hasDerivAt_eq_zero huv
        (fun s hs => (hdv s hs).continuousAt.continuousWithinAt) (by rw [eu, ev])
        (fun s hs => hdv s (Ioo_subset_Icc_self hs))
      have h3 := hbt ξ (Ioo_subset_Icc_self hξ)
      refine ⟨ξ, h3, ?_⟩
      rcases div_eq_zero_iff.1 h2 with h | h
      · exact h
      · exact absurd h (hin ξ h3).1.ne'
    have ey := hroot y hd.1 hy
    have ez := hroot z hd.2 hz
    obtain ⟨ξ, h2, h3⟩ : ∃ ξ : ℝ, |ξ - x| < κ / (n + 1) ∧ rder (cons1 b) ξ = 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact rolle y z h hd.1 hd.2 ey ez
      · exact rolle z y h hd.2 hd.1 ez ey
    exact ⟨cons1 b, y, ξ, ⟨hc, rfl⟩, hd.1, h2, ey, h3⟩
  choose c y ξ hc hy hξ ey eξ using step
  have hK : IsCompact {c : ℕ → ℤ | Bdd H c ∧ c 0 = 1} :=
    (isCompact_bdd (H : ℤ)).inter_right (isClosed_eq (continuous_apply 0) continuous_const)
  obtain ⟨c', ⟨hcB, hc0⟩, φ, hφ, hlim⟩ := hK.tendsto_subseq hc
  have h2 : Tendsto (fun n : ℕ => κ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hto : ∀ u : ℕ → ℝ, (∀ n : ℕ, |u n - x| < κ / (n + 1)) →
      Tendsto (fun n => ((u (φ n) : ℝ) : ℂ)) atTop (𝓝 (x : ℂ)) := fun u hu => by
    have h3 : Tendsto u atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact (hu n).le) h2
    exact (Complex.continuous_ofReal.tendsto x).comp (h3.comp hφ.tendsto_atTop)
  have hn : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have hbdd : ∀ᶠ n in atTop, Bdd H ((c ∘ φ) n) := Eventually.of_forall fun n => (hc _).1
  have v1 := tendsto_val hn hcB (hto y hy) hlim hbdd
  have v2 := tendsto_dval hn hcB (hto ξ hξ) hlim hbdd
  refine (mem_D_iff hH).2 ⟨h0, h1, c', hcB, hc0, ?_, ?_⟩
  · refine tendsto_nhds_unique v1 (tendsto_const_nhds.congr fun n => ?_)
    simp [val_ofReal, ey]
  · refine tendsto_nhds_unique v2 ((tendsto_const_nhds (x := (0 : ℂ))).congr' ?_)
    filter_upwards [(hto ξ hξ).eventually_ne (by exact_mod_cast h0.ne' : (x : ℂ) ≠ 0)] with n hn'
    have h3 := ofReal_mul_dval (c (φ n)) (ξ (φ n))
    rw [eξ, Complex.ofReal_zero, mul_eq_zero] at h3
    exact (h3.resolve_left hn').symm

/-! ### Small pieces of `𝒟_h` and `Δ_h` at a live reference -/

theorem LiveAt.pos (h : LiveAt H t) : 0 < t ∧ t < 1 := by
  obtain ⟨_, _, R, _⟩ := h
  exact ⟨R.t0, R.t1⟩

theorem LiveAt.mem_D (hH : 1 ≤ H) (h : LiveAt H t) : t ∈ Spec.D H := by
  obtain ⟨_, a, R, _⟩ := h
  exact (mem_D_iff hH).2 ⟨R.t0, R.t1, a, R.bdd, R.a0, R.qual⟩

/-- `x` is a multiple zero of an admissible series with infinitely many digits less than `H` and
infinitely many digits larger than `-H`. `Pronic/ActiveTraces.lean` proves that such a point is
active. -/
def Flexible (H : ℕ) (x : ℝ) : Prop :=
  ∃ f : ℕ → ℤ, Bdd H f ∧ f 0 = 1 ∧ Q f x ∧ (∀ n, ∃ j, n ≤ j ∧ f j < H) ∧
    ∀ n, ∃ j, n ≤ j ∧ -(H : ℤ) < f j

/-- Next to the double zero `t` of a live reference there are arbitrarily small relatively clopen
pieces of `𝒟_h` and `Δ_h` that contain a common point `x ≠ t`. -/
theorem LiveAt.real_pieces (hH : 1 ≤ H) (hL : LiveAt H t) (hε : 0 < ε) :
    ∃ K L : Set ℝ, IsClosed K ∧ IsClosed L ∧ Disjoint K L ∧ Spec.D H ∪ Spec.Delta H ⊆ K ∪ L ∧
      K ⊆ Metric.ball t ε ∧ ∃ x ∈ K, x ≠ t ∧ x ∈ Spec.D H ∧ x ∈ Spec.Delta H ∧ Flexible H x := by
  obtain ⟨m, a, R, hlive⟩ := hL
  obtain ⟨ρ, P⟩ := R.exists_radius
  have ht0 := R.t0
  have hm1 := R.m1
  have hmH := R.mh
  set S : Set ℂ := Spec.C H ∪ (fun x : ℝ => (x : ℂ)) '' Spec.D H with hSdef
  have hS : ∀ ρ, Radius H m t ρ →
      Metric.ball (t : ℂ) ρ ∩ S ⊆ zeros t ρ {c | Bdd H c ∧ 1 ≤ c 0} := by
    rintro ρ P z ⟨hz, hz' | ⟨x, hx, rfl⟩⟩
    · exact P.cover ⟨hz, hz'⟩
    · obtain ⟨-, -, c, h1, h2, h3⟩ := (mem_D_iff hH).1 hx
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact ⟨hz.le, c, ⟨h1, by rw [h2]⟩, h3⟩
  have hnorm : ∀ x : ℝ, ‖(x : ℂ) - t‖ = |x - t| := fun x => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨ε₁, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ ρ ∧ e ≤ t / 2 :=
    ⟨min ε (min ρ (t / 2)), lt_min hε (lt_min P.pos (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the pieces in the plane
  obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, x, hxK, hxt, hxD, hxΔ, hxF⟩ : ∃ K L : Set ℂ, IsClosed K ∧
      IsClosed L ∧ Disjoint K L ∧ S ⊆ K ∪ L ∧ K ⊆ Metric.ball (t : ℂ) ε₁ ∧
      ∃ x : ℝ, (x : ℂ) ∈ K ∧ x ≠ t ∧ x ∈ Spec.D H ∧ x ∈ Spec.Delta H ∧ Flexible H x := by
    rcases hlive with ⟨η, hη, hlev⟩ | hA
    · -- descending levels
      obtain ⟨δ, hδ, hδ'⟩ := R.tails_pos hη
      obtain ⟨ε₂, hf0, hf1, hf2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε₁ ∧ e ≤ δ :=
        ⟨min ε₁ δ, lt_min he0 hδ, min_le_left _ _, min_le_right _ _⟩
      obtain ⟨n₀, hn₀⟩ := R.localize P he0
      obtain ⟨n₁, hn₁⟩ := R.exists_double P hf0 (hf1.trans he2) (hf1.trans he3)
      obtain ⟨N, hN, hNm, hNs⟩ := hlev (max (max n₀ n₁) 2)
      have hN0 : n₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
      have hN1 : n₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
      have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
      obtain ⟨j, hj, hjm, -⟩ := hlev (N + 1)
      have hG : Near H m t ρ a t :=
        ⟨R.bdd, R.a0, fun j hj => (R.dig j hj).1, by simpa using P.pos.le, R.zero⟩
      obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, hKmem⟩ := P.clopen_pair (hS ρ P) hG hN2 hNm hjm he2
        (fun c hc hb _ z hz hQ => by
          obtain ⟨l, h1, -, h3, -⟩ := hc
          exact hn₀ c (fun i hi => h3 i (by omega)) hb z hz hQ)
      obtain ⟨c, c1, c2, -, hcB, hpos⟩ := R.desc_series P hδ' hN2 hNm hNs
      obtain ⟨f, hfB, hfc, hfree, hloose, x, hx, hxt, hQ⟩ := hn₁ N hN1 c hcB c1 (by omega) (by omega)
        (fun s hs => hpos s (hs.trans (hf1.trans he2)) (hs.trans hf2))
      have hfa : ∀ i < N, f i = a i := fun i hi => by rw [hfc i hi.le, c1 i hi]
      have hf1' : f 0 = 1 := by rw [hfa 0 (by omega), R.a0]
      have hxρ : |x - t| < ρ := hx.trans_le (hf1.trans he2)
      obtain ⟨h0, h1⟩ := P.real hxρ.le
      exact ⟨K, L, hK, hL, hdisj, hcov, hKb, x,
        hKmem f ⟨N, le_rfl, by omega, hfa, by rw [hfc N le_rfl, c2]; omega⟩ hfB (by rw [hf1']) x
          (by rw [hnorm]; exact hxρ.le) hQ,
        hxt, (mem_D_iff hH).2 ⟨h0, h1, f, hfB, hf1', hQ⟩, P.mem_Delta hfB hf1' hfree hxρ hQ,
        f, hfB, hf1', hQ, hloose, hfree⟩
    · -- ascending levels
      obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, htK, -⟩ :=
        R.small_clopen_asc' hA hS subset_union_left he0
      have htL : (t : ℂ) ∈ Lᶜ := fun h => Set.disjoint_left.1 hdisj htK h
      obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hL.isOpen_compl _ htL
      obtain ⟨ε₂, hf0, hf1, hf2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε₁ ∧ e ≤ δ :=
        ⟨min ε₁ δ, lt_min he0 hδ, min_le_left _ _, min_le_right _ _⟩
      obtain ⟨n₁, hn₁⟩ := R.exists_double P hf0 (hf1.trans he2) (hf1.trans he3)
      obtain ⟨N, hN, hNH, -⟩ := hA (max n₁ 2)
      have hN1 : n₁ ≤ N := (le_max_left _ _).trans hN
      have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
      set c : ℕ → ℤ := Function.update a N (a N + 1) with hc
      have c1 : ∀ i, i ≠ N → c i = a i := fun i hi => Function.update_of_ne hi _ _
      have c2 : c N = a N + 1 := Function.update_self _ _ _
      have hcB : Bdd H c := fun i => by
        by_cases h : i = N
        · have := (R.dig N hN2).1
          rw [h, c2, abs_le]; constructor <;> omega
        · rw [c1 i h]; exact R.bdd i
      have hpos : ∀ s : ℝ, |s - t| ≤ ε₂ → 0 < rval c s := fun s hs => by
        have hsρ := hs.trans (hf1.trans he2)
        obtain ⟨h0, h1⟩ := P.real hsρ
        have h3 := rval_sub_shift hcB R.bdd (k := N) (fun i hi => c1 i hi.ne) h0 h1
        have h5 : rval (fun i => c (i + N) - a (i + N)) s = 1 := by
          rw [rval_cons (hcB.sub_shift R.bdd N) h0 h1]
          have e2 : ∀ i : ℕ, ((c (i + 1 + N) - a (i + 1 + N) : ℤ) : ℝ) * s ^ (i + 1) = 0 :=
            fun i => by rw [c1 _ (by omega)]; simp
          simp only [e2, tsum_zero, add_zero, zero_add, c2]
          push_cast; ring
        rw [h5, mul_one] at h3
        have h6 := P.nonneg R.bdd R.a0_pos (z := (t : ℂ)) (by simpa using P.pos.le) R.qual hsρ
        have := pow_pos h0 N
        linarith
      obtain ⟨f, hfB, hfc, hfree, hloose, x, hx, hxt, hQ⟩ := hn₁ N hN1 c hcB (fun i hi => c1 i hi.ne)
        (by omega) (by omega) hpos
      have hf1' : f 0 = 1 := by rw [hfc 0 (by omega), c1 0 (by omega), R.a0]
      have hxρ : |x - t| < ρ := hx.trans_le (hf1.trans he2)
      obtain ⟨h0, h1⟩ := P.real hxρ.le
      have hxD : x ∈ Spec.D H := (mem_D_iff hH).2 ⟨h0, h1, f, hfB, hf1', hQ⟩
      refine ⟨K, L, hK, hL, hdisj, hcov, hKb, x, ?_, hxt, hxD, P.mem_Delta hfB hf1' hfree hxρ hQ,
        f, hfB, hf1', hQ, hloose, hfree⟩
      refine (hcov (Or.inr ⟨x, hxD, rfl⟩)).resolve_right fun h => hδ' ?_ h
      rw [Metric.mem_ball, dist_eq_norm, hnorm]
      exact hx.trans_le hf2
  -- the pieces on the line
  have hKb' : ∀ y : ℝ, (y : ℂ) ∈ K → |y - t| < ε₁ := fun y hy => by
    have := hKb hy
    rwa [Metric.mem_ball, dist_eq_norm, hnorm] at this
  refine ⟨(fun y : ℝ => (y : ℂ)) ⁻¹' K, (fun y : ℝ => (y : ℂ)) ⁻¹' L ∪ Iic 0,
    hK.preimage Complex.continuous_ofReal, (hL.preimage Complex.continuous_ofReal).union isClosed_Iic,
    ?_, ?_, fun y hy => ?_, x, hxK, hxt, hxD, hxΔ, hxF⟩
  · rw [Set.disjoint_left]
    rintro y hy (hy' | hy')
    · exact Set.disjoint_left.1 hdisj hy hy'
    · have h2 := (abs_lt.1 (hKb' y hy)).1
      have h3 : y ≤ 0 := hy'
      linarith
  · intro y hy
    by_cases h0 : 0 < y
    · have hyD : y ∈ Spec.D H := hy.elim id fun h => Delta_subset hH h h0
      rcases hcov (Or.inr ⟨y, hyD, rfl⟩) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (not_lt.1 h0))
  · rw [Metric.mem_ball, Real.dist_eq]
    exact (hKb' y hy).trans_le he1

/-! ### Components of subsets of the line -/

/-- Every neighbourhood of `w` contains infinitely many components of `S ⊆ ℝ`. -/
def ComponentsAccumulateR (S : Set ℝ) (w : ℝ) : Prop :=
  ∀ ε > 0, {K | (∃ x ∈ S, K = connectedComponentIn S x) ∧ K ⊆ Metric.ball w ε}.Infinite

/-- `S` has arbitrarily small components next to `w` that are not `{w}`. -/
def SmallComponentsR (S : Set ℝ) (w : ℝ) : Prop :=
  ∀ ε > 0, ∃ x ∈ S, x ≠ w ∧ connectedComponentIn S x ⊆ Metric.ball w ε

theorem ComponentsAccumulateR.infinite {S : Set ℝ} {w : ℝ} (h : ComponentsAccumulateR S w) :
    Spec.InfinitelyManyComponentsR S := Set.Infinite.mono
    (fun K (hK : K ∈ {K | (∃ x ∈ S, K = connectedComponentIn S x) ∧ K ⊆ Metric.ball w 1}) => hK.1)
    (h 1 one_pos)

theorem SmallComponentsR.accumulate {S : Set ℝ} {w : ℝ} (h : SmallComponentsR S w) :
    ComponentsAccumulateR S w := by
  intro ε hε hfin
  have h1 : ∀ K ∈ {K | (∃ x ∈ S, K = connectedComponentIn S x) ∧ K ⊆ Metric.ball w ε},
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), K ⊆ Metric.ball w δ → K ⊆ {w} := by
    intro K _
    by_cases hK : K ⊆ {w}
    · exact Eventually.of_forall fun _ _ => hK
    · obtain ⟨y, hy, hyw⟩ := Set.not_subset.1 hK
      have hd : 0 < |y - w| := abs_pos.2 (sub_ne_zero.2 hyw)
      filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ hsub
      have := hsub hy
      rw [Metric.mem_ball, Real.dist_eq] at this
      exact absurd (this.trans hδ.2) (lt_irrefl _)
  obtain ⟨δ, hδ1, hδ2⟩ := (((eventually_all_finite hfin).2 h1).and (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨x, hxS, hxw, hxc⟩ := h δ hδ2.1
  exact hxw (hδ1 _ ⟨⟨x, hxS, rfl⟩, hxc.trans (Metric.ball_subset_ball hδ2.2.le)⟩ hxc
    (mem_connectedComponentIn hxS))

/-- Relatively clopen pieces give small components. -/
theorem smallComponentsR_of_pieces {S : Set ℝ} {w : ℝ} (h : ∀ ε > 0, ∃ K L : Set ℝ, IsClosed K ∧
    IsClosed L ∧ Disjoint K L ∧ S ⊆ K ∪ L ∧ K ⊆ Metric.ball w ε ∧ ∃ x ∈ K, x ≠ w ∧ x ∈ S) :
    SmallComponentsR S w := by
  intro ε hε
  obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, x, hxK, hxw, hxS⟩ := h ε hε
  refine ⟨x, hxS, hxw, Subset.trans ?_ hKb⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn K L hK hL
    ((connectedComponentIn_subset S x).trans hcov) (by rw [hdisj.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn hxS)) fun h' => Set.disjoint_left.1 hdisj hxK h'

/-- Then the complement in `(0,1)` has small components as well. -/
theorem SmallComponentsR.compl {S : Set ℝ} {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hwS : w ∈ S)
    (h : SmallComponentsR S w) : SmallComponentsR (Ioo 0 1 \ S) w := by
  intro ε hε
  obtain ⟨ε₁, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ w ∧ e ≤ 1 - w :=
    ⟨min ε (min w (1 - w)), lt_min hε (lt_min hw0 (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- a point of `S` near `w` whose component does not contain `w`
  obtain ⟨x, hxS, hxb, hwx⟩ : ∃ x ∈ S, |x - w| < ε₁ ∧ w ∉ connectedComponentIn S x := by
    obtain ⟨x, hxS, hxw, hxc⟩ := h ε₁ he0
    have hxx := mem_connectedComponentIn hxS
    by_cases hwx : w ∈ connectedComponentIn S x
    · obtain ⟨x', hxS', -, hxc'⟩ := h (min ε₁ |x - w|) (lt_min he0 (abs_pos.2 (sub_ne_zero.2 hxw)))
      have hb := hxc' (mem_connectedComponentIn hxS')
      rw [Metric.mem_ball, Real.dist_eq] at hb
      refine ⟨x', hxS', hb.trans_le (min_le_left _ _), fun hwx' => ?_⟩
      have h2 : x ∈ connectedComponentIn S x' := by
        rw [connectedComponentIn_eq hwx', ← connectedComponentIn_eq hwx]; exact hxx
      have h3 := hxc' h2
      rw [Metric.mem_ball, Real.dist_eq] at h3
      exact absurd (h3.trans_le (min_le_right _ _)) (lt_irrefl _)
    · have hb := hxc hxx
      rw [Metric.mem_ball, Real.dist_eq] at hb
      exact ⟨x, hxS, hb, hwx⟩
  -- a point of the complement between them
  obtain ⟨y, hy, hyS⟩ : ∃ y ∈ uIcc x w, y ∉ S := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hwx (isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hcon right_mem_uIcc)
  rw [abs_lt] at hxb
  rw [mem_uIcc] at hy
  have hyU : y ∈ Ioo (0 : ℝ) 1 \ S := by
    refine ⟨⟨?_, ?_⟩, hyS⟩ <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hxb.1, hxb.2]
  refine ⟨y, hyU, fun h => hyS (h ▸ hwS), fun z hz => ?_⟩
  -- its component is an interval that contains neither `x` nor `w`
  have hsub := connectedComponentIn_subset (Ioo (0 : ℝ) 1 \ S) y
  have hbt := (isPreconnected_connectedComponentIn (F := Ioo (0 : ℝ) 1 \ S) (x := y)).ordConnected.uIcc_subset
    (mem_connectedComponentIn hyU) hz
  have hx' : x ∉ uIcc y z := fun h => (hsub (hbt h)).2 hxS
  have hw' : w ∉ uIcc y z := fun h => (hsub (hbt h)).2 hwS
  rw [mem_uIcc] at hx' hw'
  simp only [not_or, not_and, not_le] at hx' hw'
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  by_contra hcon
  rw [not_and_or, not_lt, not_lt] at hcon
  rcases hcon with hcon | hcon <;> rcases hy with hy | hy <;>
    first
      | linarith [hx'.1 (by linarith [hy.1, hy.2]), hxb.1, hxb.2, hy.1, hy.2]
      | linarith [hx'.2 (by linarith [hy.1, hy.2, hxb.1, hxb.2]), hxb.1, hxb.2, hy.1, hy.2]
      | linarith [hw'.1 (by linarith [hy.1, hy.2]), hxb.1, hxb.2, hy.1, hy.2]
      | linarith [hw'.2 (by linarith [hy.1, hy.2, hxb.1, hxb.2]), hxb.1, hxb.2, hy.1, hy.2]

/-! ### Theorem D at the heights `h ≥ 5` -/

/-- **Real double zeros next to a live reference.** The components of `𝒟_h`, of its complement in
`(0,1)` and of `Δ_h` accumulate at the double zero of the reference. -/
theorem LiveAt.accumulateR (hH : 1 ≤ H) (hL : LiveAt H t) :
    ComponentsAccumulateR (Spec.D H) t ∧ ComponentsAccumulateR (Ioo 0 1 \ Spec.D H) t ∧
      ComponentsAccumulateR (Spec.Delta H) t := by
  have h1 : SmallComponentsR (Spec.D H) t := smallComponentsR_of_pieces fun ε hε => by
    obtain ⟨K, L, hK, hL, hd, hc, hb, x, hx, hxt, hxD, -⟩ := hL.real_pieces hH hε
    exact ⟨K, L, hK, hL, hd, subset_union_left.trans hc, hb, x, hx, hxt, hxD⟩
  have h2 : SmallComponentsR (Spec.Delta H) t := smallComponentsR_of_pieces fun ε hε => by
    obtain ⟨K, L, hK, hL, hd, hc, hb, x, hx, hxt, -, hxΔ, -⟩ := hL.real_pieces hH hε
    exact ⟨K, L, hK, hL, hd, subset_union_right.trans hc, hb, x, hx, hxt, hxΔ⟩
  exact ⟨h1.accumulate, (h1.compl hL.pos.1 hL.pos.2 (hL.mem_D hH)).accumulate, h2.accumulate⟩

/-- Every nonpronic height `h ≥ 5` has a live reference. -/
theorem exists_liveAt {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : ∃ t, LiveAt h t := by
  rcases height_cases h h5 hp with ⟨p, h1, h2, h3, h4⟩ | ⟨q, k, h1, h2, rfl⟩
  · exact ⟨_, (rational_anchor h1 h2 h3 h4).1⟩
  · obtain ⟨t, -, -, h3⟩ := square_anchor q k h1 h2
    exact ⟨t, h3⟩

/-- **Theorem D(i) for `h ≥ 5`.** At every nonpronic height `h ≥ 5` the set `𝒟_h` of real double
zeros, its complement in `(0,1)` and `Δ_h` have infinitely many connected components. -/
theorem theoremD_large {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : Spec.RealTracesSplit h := by
  obtain ⟨t, ht⟩ := exists_liveAt h5 hp
  obtain ⟨h1, h2, h3⟩ := ht.accumulateR (by omega)
  exact ⟨h1.infinite, h2.infinite, h3.infinite⟩

/-- The statement at all nonpronic heights follows from its cases `h = 1`, `3` and `4`. -/
theorem theoremD_of (h1 : Spec.RealTracesSplit 1) (h3 : Spec.RealTracesSplit 3)
    (h4 : Spec.RealTracesSplit 4) : Spec.TheoremD := by
  intro h h0 hp
  rcases lt_or_ge h 5 with h5 | h5
  · interval_cases h
    · exact h1
    · exact absurd ⟨2, le_rfl, by norm_num⟩ hp
    · exact h3
    · exact h4
  · exact theoremD_large h5 hp

end

end Pronic.Cascade
