import Pronic.Components

/-!
# Infinitely many components next to `q²`, for `3 ≤ q ≤ 7`, by explicit series

Eventually periodic references `F = g²/(1 - z^r)` with `g ∈ ℤ[z]`: Proposition 6.8 and Table 1 of the
paper. The theorem `explicit` turns one row of the table into the component count at one height; its
hypotheses are finite computations with integers and rational numbers. It settles the thirteen
heights `7, 8, 14, 15, 16, 23, 24, 34, 35, 36, 47, 48, 49`.
-/

open Filter Topology Set

namespace Pronic.Cascade

noncomputable section

/-- The sequence with initial block `P` followed by the period `T`. -/
def per (P T : List ℤ) (n : ℕ) : ℤ :=
  if n < P.length then P.getD n 0 else T.getD ((n - P.length) % T.length) 0

theorem per_block {P T : List ℤ} {n : ℕ} (h : n < P.length) : per P T n = P.getD n 0 := by
  simp [per, h]

theorem per_period (P T : List ℤ) (i : ℕ) : per P T (i + P.length) = T.getD (i % T.length) 0 := by
  have h : ¬ i + P.length < P.length := by omega
  simp only [per, h, ite_false, Nat.add_sub_cancel]

/-- Closed form of an eventually periodic series. -/
theorem per_closed {B : ℤ} {P T : List ℤ} (hc : Bdd B (per P T)) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t ^ T.length) * rval (per P T) t =
      (1 - t ^ T.length) * ∑ i ∈ Finset.range P.length, (P.getD i 0 : ℝ) * t ^ i +
        t ^ P.length * ∑ i ∈ Finset.range T.length, (T.getD i 0 : ℝ) * t ^ i := by
  have hW : Bdd B fun i => per P T (i + P.length) := fun i => hc _
  set W := rval (fun i => per P T (i + P.length)) t with hWdef
  have e1 : rval (per P T) t = ∑ i ∈ Finset.range P.length, (P.getD i 0 : ℝ) * t ^ i + t ^ P.length * W := by
    rw [hWdef]
    unfold rval
    rw [← (summable_rval hc h0 h1).sum_add_tsum_nat_add P.length, ← tsum_mul_left]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [per_block (Finset.mem_range.1 hi)]
    · exact tsum_congr fun i => by ring
  have e2 : W = ∑ i ∈ Finset.range T.length, (T.getD i 0 : ℝ) * t ^ i + t ^ T.length * W := by
    conv_lhs => rw [hWdef]
    rw [hWdef]
    unfold rval
    conv_lhs => rw [← (summable_rval hW h0 h1).sum_add_tsum_nat_add T.length]
    rw [← tsum_mul_left]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        rw [per_period, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]
    · refine tsum_congr fun i => ?_
      show (per P T (i + T.length + P.length) : ℝ) * t ^ (i + T.length) =
        t ^ T.length * ((per P T (i + P.length) : ℝ) * t ^ i)
      rw [per_period, per_period, Nat.add_mod_right]
      ring
  rw [e1]
  linear_combination (t ^ P.length) * e2

/-- The comparison inequalities at a larger point imply those at a smaller one. -/
theorem ineq_mono {l h t T : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) (h0 : 0 < t) (htT : t ≤ T) (hT : T < 1)
    (I1 : l * T / (1 - T) < 2) (I2 : l * T ^ 2 / (1 - T) ^ 2 < 1)
    (I3 : 0 < 2 - l * T - h * T ^ 3 / (1 - T) ^ 2) :
    l * t / (1 - t) < 2 ∧ l * t ^ 2 / (1 - t) ^ 2 < 1 ∧ 0 < 2 - l * t - h * t ^ 3 / (1 - t) ^ 2 := by
  have hT0 : 0 < T := lt_of_lt_of_le h0 htT
  have a1 : 0 < 1 - T := by linarith
  have a2 : 1 - T ≤ 1 - t := by linarith
  refine ⟨lt_of_le_of_lt ?_ I1, lt_of_le_of_lt ?_ I2, lt_of_lt_of_le I3 ?_⟩
  · gcongr
  · gcongr
  · have b1 : l * t ≤ l * T := by gcongr
    have b2 : h * t ^ 3 / (1 - t) ^ 2 ≤ h * T ^ 3 / (1 - T) ^ 2 := by gcongr
    linarith

/-- One row of Table 1 at one height. The digit with index `i₀` of the period is the one that is
changed; `M` later digits are enough to compensate. -/
theorem explicit {H : ℕ} {m : ℤ} (P T : List ℤ) (g : ℝ → ℝ) (lo hi : ℝ) (i₀ M : ℕ)
    (hP : 2 ≤ P.length) (hi₀ : i₀ < T.length) (d0 : P.getD 0 0 = 1) (d1 : |P.getD 1 0| ≤ H)
    (dP : ∀ j < P.length, 2 ≤ j → m ≤ P.getD j 0 ∧ P.getD j 0 ≤ H)
    (dT : ∀ i < T.length, m ≤ T.getD i 0 ∧ T.getD i 0 ≤ H) (hm : 1 ≤ m) (hlo : 0 < lo)
    (hhi : hi < 1) (hlh : lo < hi) (hg : Continuous g)
    (hid : ∀ s : ℝ, (1 - s ^ T.length) * ∑ i ∈ Finset.range P.length, (P.getD i 0 : ℝ) * s ^ i +
      s ^ P.length * ∑ i ∈ Finset.range T.length, (T.getD i 0 : ℝ) * s ^ i = g s ^ 2)
    (hs1 : 0 < g lo) (hs2 : g hi < 0)
    (I1 : ((H - m : ℤ) : ℝ) * hi / (1 - hi) < 2)
    (I2 : ((H - m : ℤ) : ℝ) * hi ^ 2 / (1 - hi) ^ 2 < 1)
    (I3 : 0 < 2 - ((H - m : ℤ) : ℝ) * hi - ((2 * H : ℤ) : ℝ) * hi ^ 3 / (1 - hi) ^ 2)
    (hlev : (m < T.getD i₀ 0 ∧ 1 < ∑ i ∈ Finset.range M,
        ((H : ℝ) - T.getD ((i₀ + 1 + i) % T.length) 0) * lo ^ (i + 1)) ∨
      (T.getD i₀ 0 < H ∧ 1 ≤ ∑ i ∈ Finset.range M,
        ((T.getD ((i₀ + 1 + i) % T.length) 0 : ℝ) - m) * lo ^ (i + 1))) :
    ∃ t : ℝ, lo < t ∧ t < hi ∧ LiveAt H t := by
  have hT : 0 < T.length := by omega
  set c := per P T with hc
  have hmH : m ≤ H := by have := dT i₀ hi₀; omega
  have hdT : ∀ i, m ≤ c (i + P.length) ∧ c (i + P.length) ≤ H := fun i => by
    rw [hc, per_period]; exact dT _ (Nat.mod_lt _ hT)
  have hdig : ∀ j, 2 ≤ j → m ≤ c j ∧ c j ≤ H := fun j hj => by
    rcases lt_or_ge j P.length with h | h
    · rw [hc, per_block h]; exact dP j h hj
    · have := hdT (j - P.length)
      rwa [Nat.sub_add_cancel h] at this
  have hB : Bdd H c := fun n => by
    match n with
    | 0 => rw [hc, per_block (by omega), d0, abs_one]; omega
    | 1 => rw [hc, per_block (by omega)]; exact d1
    | n + 2 =>
      have := hdig (n + 2) (by omega)
      rw [abs_le]; omega
  -- the double zero
  obtain ⟨t, ⟨ht1, ht2⟩, hgt⟩ : ∃ t ∈ Ioo lo hi, g t = 0 := by
    have := intermediate_value_Ioo' hlh.le hg.continuousOn
    obtain ⟨t, ht, h⟩ := this ⟨hs2, hs1⟩
    exact ⟨t, ht, h⟩
  have h0 : 0 < t := by linarith
  have h1 : t < 1 := by linarith
  have hval : ∀ s, 0 < s → s < 1 → (1 - s ^ T.length) * rval c s = g s ^ 2 := fun s hs0 hs1 => by
    rw [hc, per_closed hB hs0 hs1, hid]
  have hpow : ∀ s : ℝ, 0 < s → s < 1 → 0 < 1 - s ^ T.length := fun s hs0 hs1 => by
    have := pow_lt_one₀ hs0.le hs1 hT.ne'
    linarith
  have hz : rval c t = 0 := by
    have := hval t h0 h1
    rw [hgt] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (hpow t h0 h1).ne'
  have hd : rder c t = 0 := rder_eq_zero hB h0 h1 hz (by
    filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    have h2 := hval s hs.1 hs.2
    have h3 : 0 ≤ (1 - s ^ T.length) * rval c s := by rw [h2]; positivity
    exact (mul_nonneg_iff_of_pos_left (hpow s hs.1 hs.2)).1 h3)
  have hl : (0 : ℝ) ≤ ((H - m : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ H - m)
  obtain ⟨J1, J2, J3⟩ := ineq_mono hl (by positivity : (0 : ℝ) ≤ ((2 * H : ℤ) : ℝ)) h0 ht2.le hhi I1 I2 I3
  have R : Ref H m c t := ⟨hm, hmH, by rw [hc, per_block (by omega)]; exact d0, hB 1, hdig, h0, h1, hz,
    hd, J1, J2, J3⟩
  refine ⟨t, ht1, ht2, _, _, R, ?_⟩
  -- the levels `N = |P| + i₀ + r n`
  have hper : ∀ n i, c (P.length + i₀ + T.length * n + 1 + i) = T.getD ((i₀ + 1 + i) % T.length) 0 :=
    fun n i => by
      rw [hc, show P.length + i₀ + T.length * n + 1 + i = (i₀ + 1 + i + T.length * n) + P.length by ring,
        per_period, Nat.add_mul_mod_self_left]
  have hper0 : ∀ n, c (P.length + i₀ + T.length * n) = T.getD i₀ 0 := fun n => by
    rw [hc, show P.length + i₀ + T.length * n = (i₀ + T.length * n) + P.length by ring, per_period,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi₀]
  have hlarge : ∀ n, n ≤ P.length + i₀ + T.length * n := fun n => by nlinarith
  have hsum : ∀ (x y : ℤ) (n : ℕ), Summable fun i : ℕ =>
      ((x : ℝ) + y * (c (P.length + i₀ + T.length * n + 1 + i) : ℝ)) * t ^ (i + 1) := fun x y n => by
    have s1 := (summable_geometric_of_lt_one h0.le h1).mul_left (x * t)
    have s2 := (summable_rval (c := fun i => c (P.length + i₀ + T.length * n + 1 + i))
      (fun i => hB _) h0 h1).mul_left (y * t)
    refine (s1.add s2).congr fun i => ?_
    ring
  rcases hlev with ⟨hd1, hd2⟩ | ⟨ha1, ha2⟩
  · left
    set S := ∑ i ∈ Finset.range M, ((H : ℝ) - T.getD ((i₀ + 1 + i) % T.length) 0) * lo ^ (i + 1) with hS
    refine ⟨S - 1, by linarith, fun n => ⟨_, hlarge n, by rw [hper0]; exact hd1, ?_⟩⟩
    have h2 : Summable fun i : ℕ => (((H : ℤ) : ℝ) - c (P.length + i₀ + T.length * n + 1 + i)) * t ^ (i + 1) :=
      (hsum H (-1) n).congr fun i => by push_cast; ring
    have h3 : S ≤ ∑ i ∈ Finset.range M,
        (((H : ℤ) : ℝ) - c (P.length + i₀ + T.length * n + 1 + i)) * t ^ (i + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hper]
      have h4 := (dT ((i₀ + 1 + i) % T.length) (Nat.mod_lt _ hT)).2
      have h5 : (0 : ℝ) ≤ (H : ℝ) - T.getD ((i₀ + 1 + i) % T.length) 0 := by
        have : (T.getD ((i₀ + 1 + i) % T.length) 0 : ℝ) ≤ (H : ℝ) := by exact_mod_cast h4
        linarith
      push_cast
      gcongr
    have h6 := h2.sum_le_tsum (Finset.range M) (fun i _ => by
      have h4 := (hdT (i₀ + 1 + i + T.length * n)).2
      rw [show i₀ + 1 + i + T.length * n + P.length = P.length + i₀ + T.length * n + 1 + i by ring] at h4
      have h5 : (c (P.length + i₀ + T.length * n + 1 + i) : ℝ) ≤ ((H : ℤ) : ℝ) := by exact_mod_cast h4
      exact mul_nonneg (by linarith) (by positivity))
    linarith
  · right
    intro n
    refine ⟨_, hlarge n, by rw [hper0]; exact ha1, ha2.trans ?_⟩
    have h2 : Summable fun i : ℕ => ((c (P.length + i₀ + T.length * n + 1 + i) : ℝ) - m) * t ^ (i + 1) :=
      (hsum (-m) 1 n).congr fun i => by push_cast; ring
    have h3 : ∑ i ∈ Finset.range M, ((T.getD ((i₀ + 1 + i) % T.length) 0 : ℝ) - m) * lo ^ (i + 1) ≤
        ∑ i ∈ Finset.range M, ((c (P.length + i₀ + T.length * n + 1 + i) : ℝ) - m) * t ^ (i + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hper]
      have h4 := (dT ((i₀ + 1 + i) % T.length) (Nat.mod_lt _ hT)).1
      have h5 : (0 : ℝ) ≤ (T.getD ((i₀ + 1 + i) % T.length) 0 : ℝ) - m := by
        have : (m : ℝ) ≤ T.getD ((i₀ + 1 + i) % T.length) 0 := by exact_mod_cast h4
        linarith
      gcongr
    have h6 := h2.sum_le_tsum (Finset.range M) (fun i _ => by
      have h4 := (hdT (i₀ + 1 + i + T.length * n)).1
      rw [show i₀ + 1 + i + T.length * n + P.length = P.length + i₀ + T.length * n + 1 + i by ring] at h4
      have h5 : (m : ℝ) ≤ c (P.length + i₀ + T.length * n + 1 + i) := by exact_mod_cast h4
      exact mul_nonneg (by linarith) (by positivity))
    exact h3.trans h6

/-- The conclusion at one square-adjacent height: small clopen parts next to a point between
`1/(q+1)` and `1/q`. -/
def PartsBetween (h q : ℕ) : Prop := ∃ t : ℝ, 1 / ((q : ℝ) + 1) < t ∧ t < 1 / (q : ℝ) ∧ LiveAt h t

theorem PartsBetween.of_mem {h q : ℕ} {lo hi : ℝ} (h1 : 1 / ((q : ℝ) + 1) ≤ lo)
    (h2 : hi ≤ 1 / (q : ℝ)) (h3 : ∃ t : ℝ, lo < t ∧ t < hi ∧ LiveAt h t) : PartsBetween h q := by
  obtain ⟨t, h4, h5, h6⟩ := h3
  exact ⟨t, by linarith, by linarith, h6⟩

/-- Checks one row of Table 1. -/
macro "check_row" : tactic => `(tactic| (
  all_goals first
    | decide
    | fun_prop
    | (intro s; simp [Finset.sum_range_succ]; ring)
    | (norm_num [Finset.sum_range_succ]; done)
    | (left; norm_num [Finset.sum_range_succ]; done)
    | (right; norm_num [Finset.sum_range_succ]; done)))

theorem height_7 : PartsBetween 7 3 :=
  PartsBetween.of_mem (lo := 2932 / 10000) (hi := 2934 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 3) [1, -6, 7, 4, 5, 7, 5, 5] [5, 5, 6, 3, 6]
        (fun z => 1 - 3 * z - z ^ 2 - z ^ 3 - z ^ 4 - z ^ 5 + z ^ 6) _ _ 2 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_8 : PartsBetween 8 3 :=
  PartsBetween.of_mem (lo := 2864 / 10000) (hi := 2866 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 4) [1, -6, 6, 8, 4] [4, 5]
        (fun z => 1 - 3 * z - 2 * z ^ 2 + z ^ 3) _ _ 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_14 : PartsBetween 14 4 :=
  PartsBetween.of_mem (lo := 2208 / 10000) (hi := 2209 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 8) [1, -8, 12, 13, 14, 12] [13, 10, 13]
        (fun z => 1 - 4 * z - 2 * z ^ 2 - 2 * z ^ 3 + z ^ 4) _ _ 1 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_15 : PartsBetween 15 4 :=
  PartsBetween.of_mem (lo := 2208 / 10000) (hi := 2209 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 9) [1, -8, 12, 13, 14, 12] [13, 10, 13]
        (fun z => 1 - 4 * z - 2 * z ^ 2 - 2 * z ^ 3 + z ^ 4) _ _ 1 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_16 : PartsBetween 16 4 :=
  PartsBetween.of_mem (lo := 2208 / 10000) (hi := 2209 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 10) [1, -8, 12, 13, 14, 12] [13, 10, 13]
        (fun z => 1 - 4 * z - 2 * z ^ 2 - 2 * z ^ 3 + z ^ 4) _ _ 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_23 : PartsBetween 23 5 :=
  PartsBetween.of_mem (lo := 1814 / 10000) (hi := 1815 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 15) [1, -10, 20, 22, 19] [16, 20]
        (fun z => 1 - 5 * z - 3 * z ^ 2 + z ^ 3) _ _ 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_24 : PartsBetween 24 5 :=
  PartsBetween.of_mem (lo := 1814 / 10000) (hi := 1815 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 16) [1, -10, 20, 22, 19] [16, 20]
        (fun z => 1 - 5 * z - 3 * z ^ 2 + z ^ 3) _ _ 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_34 : PartsBetween 34 6 :=
  PartsBetween.of_mem (lo := 1551 / 10000) (hi := 1552 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 24) [1, -12, 31, 26, 26, 32, 33] [30, 34]
        (fun z => 1 - 6 * z - 3 * z ^ 2 + z ^ 3 - z ^ 4) _ _ 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_35 : PartsBetween 35 6 :=
  PartsBetween.of_mem (lo := 1551 / 10000) (hi := 1552 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 25) [1, -12, 31, 26, 26, 32, 33] [30, 34]
        (fun z => 1 - 6 * z - 3 * z ^ 2 + z ^ 3 - z ^ 4) _ _ 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_36 : PartsBetween 36 6 :=
  PartsBetween.of_mem (lo := 1551 / 10000) (hi := 1552 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 26) [1, -12, 31, 26, 26, 32, 33] [30, 34]
        (fun z => 1 - 6 * z - 3 * z ^ 2 + z ^ 3 - z ^ 4) _ _ 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_47 : PartsBetween 47 7 :=
  PartsBetween.of_mem (lo := 1330 / 10000) (hi := 1331 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 35) [1, -14, 42, 44, 44] [36, 45]
        (fun z => 1 - 7 * z - 4 * z ^ 2 + z ^ 3) _ _ 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_48 : PartsBetween 48 7 :=
  PartsBetween.of_mem (lo := 1330 / 10000) (hi := 1331 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 36) [1, -14, 42, 44, 44] [36, 45]
        (fun z => 1 - 7 * z - 4 * z ^ 2 + z ^ 3) _ _ 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

theorem height_49 : PartsBetween 49 7 :=
  PartsBetween.of_mem (lo := 1341 / 10000) (hi := 1342 / 10000) (by norm_num) (by norm_num)
    (by
      refine explicit (m := 37) [1, -14, 43, 37, 39, 47, 38, 49, 40, 38, 41, 42] [39, 39, 43]
        (fun z => 1 - 7 * z - 3 * z ^ 2 - 3 * z ^ 3 + z ^ 4 - z ^ 6 + z ^ 7) _ _ 2 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      check_row)

end

end Pronic.Cascade
