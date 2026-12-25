import Pronic.Components
import Pronic.LiveWitness

/-!
# Infinitely many components next to `q²`, for `q ≥ 8`

The live square-adjacent witness of `Pronic.Live.exists_live_witness` is a reference in the sense of
`Pronic.Cascade.Ref`, so that `Ref.smallParts` applies (`square_anchor_large`). This is the main step
of Theorem C of the paper for `q ≥ 8`.
-/

open Filter Topology Set

namespace Pronic.Cascade

noncomputable section

/-- The coefficient sequence `1, -2q, a₀, a₁, …`. -/
def sq (q : ℤ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => -(2 * q)
  | n + 2 => a n

theorem rval_sq {q : ℕ} {a : ℕ → ℤ} {B : ℤ} (hB : Bdd B (sq q a)) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    rval (sq q a) t = Live.F q a t := by
  unfold rval Live.F
  rw [← (summable_rval hB h0 h1).sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sq]
  push_cast
  ring

/-- At a double zero, the digits bound the anchor from below: `m t³/(1-t)² ≤ 2 - 2qt`. -/
theorem sq_anchor {q m : ℤ} {a : ℕ → ℤ} {B : ℤ} (hB : Bdd B (sq q a)) (hm : ∀ j, m ≤ a j) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) (hz : rval (sq q a) t = 0) (hd : rder (sq q a) t = 0) :
    (m : ℝ) * t ^ 3 / (1 - t) ^ 2 ≤ 2 - 2 * q * t := by
  have s1 := summable_rval hB h0 h1
  have s2 := summable_rder hB h0 h1
  have s : Summable fun n : ℕ => (n : ℝ) * (sq q a n : ℝ) * t ^ n - 2 * ((sq q a n : ℝ) * t ^ n) :=
    s2.sub (s1.mul_left 2)
  have e : ∑' n : ℕ, ((n : ℝ) * (sq q a n : ℝ) * t ^ n - 2 * ((sq q a n : ℝ) * t ^ n)) = 0 := by
    rw [s2.tsum_sub (s1.mul_left 2), tsum_mul_left]
    have e1 : ∑' n : ℕ, (n : ℝ) * (sq q a n : ℝ) * t ^ n = 0 := hd
    have e2 : ∑' n : ℕ, (sq q a n : ℝ) * t ^ n = 0 := hz
    rw [e1, e2]; ring
  have h2 := s.sum_add_tsum_nat_add 3
  have h3 := (hasSum_succ_geom h0 h1).mul_left ((m : ℝ) * t ^ 3)
  have h4 : (m : ℝ) * t ^ 3 * (1 / (1 - t) ^ 2) ≤
      ∑' i, (((i + 3 : ℕ) : ℝ) * (sq q a (i + 3) : ℝ) * t ^ (i + 3) -
        2 * ((sq q a (i + 3) : ℝ) * t ^ (i + 3))) := by
    refine hasSum_le (fun i => ?_) h3 ((summable_nat_add_iff 3).2 s).hasSum
    have h5 : (m : ℝ) ≤ sq q a (i + 3) := by exact_mod_cast hm (i + 1)
    have h6 : 0 ≤ ((i : ℝ) + 1) * t ^ (i + 3) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    push_cast
    calc (m : ℝ) * t ^ 3 * (((i : ℝ) + 1) * t ^ i) = ((i : ℝ) + 1) * t ^ (i + 3) * (m : ℝ) := by ring
      _ ≤ ((i : ℝ) + 1) * t ^ (i + 3) * (sq q a (i + 3) : ℝ) := h7
      _ = _ := by ring
  rw [e] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sq] at h2
  push_cast at h2 h4
  have h8 : (m : ℝ) * t ^ 3 * (1 / (1 - t) ^ 2) = m * t ^ 3 / (1 - t) ^ 2 := by ring
  rw [h8] at h4
  simp only [sq] at h4
  linarith

set_option maxHeartbeats 1000000 in
/-- At each of the heights `q² - 2`, `q² - 1`, `q²`, `q ≥ 8`, the core has arbitrarily small clopen parts
next to a point `t ∈ (1/(q+1), 1/q)`. -/
theorem square_anchor_large (q k : ℕ) (hq : 8 ≤ q) (hk : k ≤ 2) :
    ∃ t : ℝ, 1 / ((q : ℝ) + 1) < t ∧ t < 1 / (q : ℝ) ∧ LiveAt (q ^ 2 - 2 + k) t := by
  obtain ⟨a, t, hdig, ht1, ht2, hpos, hzero, -, hlev⟩ := Live.exists_live_witness q k hq hk
  refine ⟨t, ht1, ht2, ?_⟩
  have hqz : (8 : ℤ) ≤ q := by exact_mod_cast hq
  have hqr : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hkz : (k : ℤ) ≤ 2 := by exact_mod_cast hk
  have hkz0 : (0 : ℤ) ≤ k := by positivity
  have hq2 : 2 ≤ q ^ 2 := by nlinarith
  have hcast : ((q ^ 2 - 2 + k : ℕ) : ℤ) = (q : ℤ) ^ 2 - 2 + k := by push_cast [Nat.cast_sub hq2]; ring
  set h : ℕ := q ^ 2 - 2 + k with hh
  set m : ℤ := (q : ℤ) ^ 2 - 2 * q + k with hm
  have hm1 : 1 ≤ m := by rw [hm]; nlinarith
  have hhm : (h : ℤ) - m = 2 * q - 2 := by rw [hcast, hm]; ring
  have h0 : 0 < t := lt_trans (by positivity) ht1
  have hqt : (q : ℝ) * t < 1 := by rwa [lt_div_iff₀ (by linarith), mul_comm] at ht2
  have h1 : t < 1 := by nlinarith
  have hB : Bdd h (sq q a) := by
    intro n
    match n with
    | 0 => simp only [sq]; rw [abs_one]; nlinarith
    | 1 => simp only [sq]; rw [abs_neg, abs_of_nonneg (by linarith), hcast]; nlinarith
    | n + 2 =>
      simp only [sq]
      have := hdig n
      rw [hcast, abs_le]
      constructor <;> linarith
  have hz : rval (sq q a) t = 0 := by rw [rval_sq hB h0 h1]; exact hzero
  have hd : rder (sq q a) t = 0 := rder_eq_zero hB h0 h1 hz (by
    filter_upwards [Ioo_mem_nhds h0 h1] with s hs
    rw [rval_sq hB hs.1 hs.2]
    exact hpos s hs.1 hs.2)
  have hl : (((h : ℤ) - m : ℤ) : ℝ) = 2 * q - 2 := by rw [hhm]; push_cast; ring
  have h1t : 0 < 1 - t := by linarith
  have hmr : ((m : ℤ) : ℝ) = (q : ℝ) ^ 2 - 2 * q + k := by rw [hm]; push_cast; ring
  have hhr : (((h : ℕ) : ℤ) : ℝ) = (q : ℝ) ^ 2 - 2 + k := by rw [hcast]; push_cast; ring
  have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have R : Ref h m (sq q a) t := by
    refine ⟨hm1, by linarith, rfl, hB 1, fun j hj => ?_, h0, h1, hz, hd, ?_, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      rw [hcast]
      exact hdig i
    · rw [hl, div_lt_iff₀ h1t]
      linarith
    · rw [hl, div_lt_one (by positivity)]
      nlinarith [mul_pos h0 h0]
    · have h2 := sq_anchor (q := q) (m := m) hB (fun j => (hdig j).1) h0 h1 hz hd
      rw [hl]
      -- `2 - ℓt - 2h t³/(1-t)² ≥ 2t - (2h - m) t³/(1-t)² > 0`
      have h3 : ((2 * (h : ℤ) : ℤ) : ℝ) * t ^ 3 / (1 - t) ^ 2 =
          (m : ℝ) * t ^ 3 / (1 - t) ^ 2 + (2 * (((h : ℕ) : ℤ) : ℝ) - m) * t ^ 3 / (1 - t) ^ 2 := by
        push_cast
        ring
      have h4 : (2 * (((h : ℕ) : ℤ) : ℝ) - m) * t ^ 3 / (1 - t) ^ 2 < 2 * t := by
        rw [div_lt_iff₀ (by positivity), hhr, hmr]
        have h5 : (2 * ((q : ℝ) ^ 2 - 2 + k) - ((q : ℝ) ^ 2 - 2 * q + k)) * t ^ 2 < 2 * (1 - t) ^ 2 := by
          have h6 : (q : ℝ) ^ 2 * t ^ 2 < 1 := by nlinarith [mul_pos (by linarith : (0 : ℝ) < q) h0]
          have h7 : (q : ℝ) * t ^ 2 < t := by nlinarith
          have h8 : t < 1 / 8 := by nlinarith
          nlinarith [mul_pos h0 h0]
        calc (2 * ((q : ℝ) ^ 2 - 2 + k) - ((q : ℝ) ^ 2 - 2 * q + k)) * t ^ 3
            = t * ((2 * ((q : ℝ) ^ 2 - 2 + k) - ((q : ℝ) ^ 2 - 2 * q + k)) * t ^ 2) := by ring
          _ < t * (2 * (1 - t) ^ 2) := by gcongr
          _ = 2 * t * (1 - t) ^ 2 := by ring
      rw [h3]
      push_cast at h2
      linarith
  -- the levels
  have htail : ∀ N, Live.tail (fun i => a i - m) t N =
      ∑' i : ℕ, ((sq q a (N + 2 + 1 + i) : ℝ) - m) * t ^ (i + 1) := fun N => by
    unfold Live.tail
    refine tsum_congr fun i => ?_
    rw [show N + 2 + 1 + i = N + 1 + i + 2 by ring]
    simp only [sq]
    push_cast
    ring
  have hsum : ∀ N, Summable fun i : ℕ => ((sq q a (N + 2 + 1 + i) : ℝ) - m) * t ^ (i + 1) := fun N => by
    have hb : Bdd (2 * h) fun i => sq q a (N + 2 + 1 + i) - m := fun i => by
      show |sq q a (N + 2 + 1 + i) - m| ≤ 2 * h
      rw [show N + 2 + 1 + i = N + 1 + i + 2 by ring]
      simp only [sq]
      have := hdig (N + 1 + i)
      rw [hcast, abs_le]
      constructor <;> linarith
    refine ((summable_rval hb h0 h1).mul_left t).congr fun i => ?_
    push_cast
    ring
  refine ⟨_, _, R, ?_⟩
  by_cases hA : ∀ n, ∃ N, n ≤ N ∧ a N < h ∧ 1 ≤ Live.tail (fun i => a i - m) t N
  · right
    intro n
    obtain ⟨N, h2, h3, h4⟩ := hA n
    rw [htail] at h4
    exact ⟨N + 2, by omega, h3, h4⟩
  · left
    simp only [not_forall, not_exists, not_and, not_le] at hA
    obtain ⟨n₀, hn₀⟩ := hA
    refine ⟨1 / (2 * q), by positivity, fun n => ?_⟩
    set N := max (max n n₀) 1 with hN
    have h2 : n ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have h3 : n₀ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    rcases hlev N (le_max_right _ _) with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · refine ⟨N + 2, by omega, h4, ?_⟩
      rw [htail] at h5
      have e : ∑' i : ℕ, ((((h : ℕ) : ℤ) : ℝ) - sq q a (N + 2 + 1 + i)) * t ^ (i + 1) =
          (2 * q - 2) * t / (1 - t) - ∑' i : ℕ, ((sq q a (N + 2 + 1 + i) : ℝ) - m) * t ^ (i + 1) := by
        have h6 : HasSum (fun i : ℕ => (2 * (q : ℝ) - 2) * t ^ (i + 1)) ((2 * q - 2) * t / (1 - t)) := by
          have := (hasSum_geometric_of_lt_one h0.le h1).mul_left ((2 * (q : ℝ) - 2) * t)
          rw [← div_eq_mul_inv] at this
          exact this.congr_fun (fun i => by ring) |> fun h => h
        rw [← (h6.sub (hsum N).hasSum).tsum_eq]
        refine tsum_congr fun i => ?_
        rw [hhr, hmr]
        ring
      rw [e]
      linarith
    · exact absurd h5 (not_le.2 (hn₀ N h3 (by rw [hcast]; exact h4)))

end

end Pronic.Cascade
