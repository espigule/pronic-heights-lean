import Pronic.RationalAnchors

/-!
# Sparse alphabets (Corollary 4.7)

Fix `p`, put `A = (p-1)²`, and let the coefficients after the constant term `1` come from an alphabet `S`.
At the height `H = p(p-1) - 1`, for every `S` with `{-(2p-1), A, A+1} ⊆ S ⊆ [-H, H]`, the point `1/p` is a
component of `𝒞(S)`. At `H = p² - 3`, for every `S` with `{-(2p-1), A-1, A, p(p-1)+1} ⊆ S ⊆ [-H, H]`,
infinitely many components of `𝒞(S)` accumulate at `1/p`. The components can be chosen so that they grow with
the alphabet and shrink uniformly to `1/p` (`corollary_4_7`).

The relatively clopen parts of the full core `𝒞_H` next to `1/p` also separate the subsets `𝒞(S)`. It is
enough to find a nonreal zero for the smallest alphabet in each of them (`Approach`).
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Filter Topology Set

namespace Pronic.Cascade

noncomputable section

open Spec (CS nonrealZeros PersistentComponents)

variable {m : ℤ} {a : ℕ → ℤ} {t ρ : ℝ} {H : ℕ} {S T S₀ : Set ℤ} {z : ℂ}

/-! ### Zeros over an alphabet -/

theorem nonrealZeros_mono (h : S ⊆ T) : nonrealZeros S ⊆ nonrealZeros T := by
  rintro z ⟨hi, d, a, h1, h2, h3, h4⟩
  exact ⟨hi, d, a, h1, h2, fun j hj hj' => h (h3 j hj hj'), h4⟩

theorem CS_mono (h : S ⊆ T) : CS S ⊆ CS T := closure_mono (nonrealZeros_mono h)

theorem val_cut {c : ℕ → ℤ} (hc0 : c 0 = 1) (d : ℕ) (z : ℂ) :
    val (cut c d) z = 1 + ∑ j ∈ Finset.Icc 1 d, (c j : ℂ) * z ^ j := by
  unfold val
  rw [tsum_eq_sum (s := insert 0 (Finset.Icc 1 d))]
  · rw [Finset.sum_insert (by simp), cut_of_le c (Nat.zero_le d), hc0]
    simp only [Int.cast_one, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [cut_of_le c (Finset.mem_Icc.1 hj).2]
  · intro n hn
    have : d < n := by
      simp only [Finset.mem_insert, Finset.mem_Icc, not_or, not_and, not_le] at hn
      exact hn.2 (Nat.one_le_iff_ne_zero.2 hn.1)
    simp [cut_of_lt c this]

/-- For an alphabet in `[-H, H]`, the zeros belong to `ℛ_H`. -/
theorem nonrealZeros_subset (hH : 1 ≤ H) (hS : S ⊆ Icc (-(H : ℤ)) H) :
    nonrealZeros S ⊆ {z | z ∈ Spec.R H ∧ z.im ≠ 0} := by
  rintro z ⟨hi, d, a, h1, h2, h3, h4⟩
  refine ⟨?_, hi⟩
  set c : ℕ → ℤ := fun i => if i = 0 then 1 else a i with hc
  have hc0 : c 0 = 1 := by simp [hc]
  have hcj : ∀ j, 1 ≤ j → c j = a j := fun j hj => by simp [hc, Nat.one_le_iff_ne_zero.1 hj]
  have hb : Bdd H (cut c d) := fun i => by
    rcases le_or_gt i d with hid | hid
    · rw [cut_of_le c hid]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [hc0, abs_one]; exact_mod_cast hH
      · rw [hcj i hi0, abs_le]; exact hS (h3 i hi0 hid)
    · rw [cut_of_lt c hid, abs_zero]; positivity
  refine root_of_seq hb (by rw [cut_of_le c (Nat.zero_le d), hc0]) (M := d) (fun n hn => cut_of_lt c hn) ?_
  rw [val_cut hc0, ← h4]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [hcj j (Finset.mem_Icc.1 hj).1]

theorem CS_subset (hH : 1 ≤ H) (hS : S ⊆ Icc (-(H : ℤ)) H) : CS S ⊆ Spec.C H :=
  closure_mono (nonrealZeros_subset hH hS)

/-! ### Small clopen parts with a zero over the smallest alphabet -/

/-- Next to `t` there are arbitrarily small relatively clopen parts of `𝒞_H` that contain a nonreal zero over
the alphabet `S₀`. -/
def Approach (S₀ : Set ℤ) (H : ℕ) (t : ℝ) : Prop := ∀ ε > 0, ∃ (z : ℂ) (K L : Set ℂ),
  z ∈ nonrealZeros S₀ ∧ z ∈ K ∧ IsClosed K ∧ IsClosed L ∧ Disjoint K L ∧ Spec.C H ⊆ K ∪ L ∧
    K ⊆ Metric.ball (t : ℂ) ε

theorem Approach.small (h : Approach S₀ H t) (hH : 1 ≤ H) (h0 : S₀ ⊆ S) (h1 : S ⊆ Icc (-(H : ℤ)) H) :
    ∀ ε > 0, SmallClopen (closure (nonrealZeros S)) t ε := fun ε hε => by
  obtain ⟨z, K, L, hz, hzK, hK, hL, hd, hc, hb⟩ := h ε hε
  exact ⟨K, L, hK, hL, hd, (CS_subset hH h1).trans hc, hb, z, hzK, subset_closure (nonrealZeros_mono h0 hz)⟩

theorem ofReal_not_mem_nonrealZeros (S : Set ℤ) (t : ℝ) : (t : ℂ) ∉ nonrealZeros S :=
  fun h => h.1 (Complex.ofReal_im t)

theorem Approach.mem (h : Approach S₀ H t) (h0 : S₀ ⊆ S) : (t : ℂ) ∈ CS S := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨z, K, L, hz, hzK, -, -, -, -, hb⟩ := h ε hε
  exact ⟨z, nonrealZeros_mono h0 hz, by rw [dist_comm]; exact hb hzK⟩

theorem Approach.persistent (h : Approach S₀ H t) (hH : 1 ≤ H) : PersistentComponents S₀ H t := by
  choose! Z K L hZ hZK hK hL hd hc hb using h
  have h : Approach S₀ H t := fun ε hε =>
    ⟨Z ε, K ε, L ε, hZ ε hε, hZK ε hε, hK ε hε, hL ε hε, hd ε hε, hc ε hε, hb ε hε⟩
  obtain ⟨e, epos, etend, eanti⟩ := exists_radii (fun e => dist (Z e) (t : ℂ)) fun e he =>
    dist_pos.2 fun h => ofReal_not_mem_nonrealZeros S₀ t (h ▸ hZ e he)
  refine ⟨fun n => Z (e n), e, fun n => (hZ _ (epos n)).1, etend, fun S h0 h1 => ?_,
    fun S T hST n => connectedComponentIn_mono _ (CS_mono hST)⟩
  have hmem : ∀ n, Z (e n) ∈ CS S := fun n => subset_closure (nonrealZeros_mono h0 (hZ _ (epos n)))
  have hcomp : ∀ n, connectedComponentIn (CS S) (Z (e n)) ⊆ Metric.ball (t : ℂ) (e n) := fun n =>
    (component_subset (hK _ (epos n)) (hL _ (epos n)) (hd _ (epos n))
      ((CS_subset hH h1).trans (hc _ (epos n))) (hmem n) (hZK _ (epos n))).trans (hb _ (epos n))
  refine ⟨fun n => ⟨hmem n, hcomp n⟩, ?_, h.mem h0,
    not_locallyConnectedAt_of_small (ofReal_not_mem_nonrealZeros S t) (h.small hH h0 h1)⟩
  -- the point `Z (e n)` is not in the later balls
  have key : ∀ n k, n < k →
      connectedComponentIn (CS S) (Z (e n)) ≠ connectedComponentIn (CS S) (Z (e k)) := by
    intro n k hnk heq
    have h2 : Z (e n) ∈ Metric.ball (t : ℂ) (e k) := hcomp k (heq ▸ mem_connectedComponentIn (hmem n))
    rw [Metric.mem_ball] at h2
    exact absurd (h2.trans_le (eanti n k hnk)) (lt_irrefl _)
  intro n k hnk
  rcases lt_trichotomy n k with h' | h' | h'
  · exact absurd hnk (key n k h')
  · exact h'
  · exact absurd hnk.symm (key k n h')

/-! ### The two families of alphabets -/

theorem central_of_two_le (p : ℤ) {j : ℕ} (hj : 2 ≤ j) : central p j = (p - 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  rfl

theorem tsum_central {p : ℤ} (hp : 3 ≤ p) (x : ℝ) :
    ∑' i : ℕ, x * (1 / (p : ℝ)) ^ (i + 1) = x / (p - 1) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < p := by linarith
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : 1 / (p : ℝ) < 1 := by rw [div_lt_one h1]; linarith
  have e : (1 : ℝ) - 1 / p = (p - 1) / p := by field_simp
  rw [tsum_mul_left, tsum_succ_pow (by positivity) h3, e]
  field_simp

/-- **Descending levels.** At the height `p² - 3` the series
`1 - (2p-1)z + A(z² + ⋯ + z^(N-1)) + (A-1)z^N + (p(p-1)+1)(z^(N+1) + ⋯ + z^M)` have nonreal zeros in small
clopen parts of the core next to `1/p`. -/
theorem approach_desc {p : ℤ} (hp : 4 ≤ p) (hH : (H : ℤ) = p ^ 2 - 3) :
    Approach {-(2 * p - 1), (p - 1) ^ 2 - 1, (p - 1) ^ 2, p * (p - 1) + 1} H (1 / (p : ℝ)) := by
  intro ε hε
  have hp3 : 3 ≤ p := by linarith
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨H', hH'⟩ : ∃ H' : ℕ, (H' : ℤ) = p * (p - 1) + 1 :=
    ⟨(p * (p - 1) + 1).toNat, Int.toNat_of_nonneg (by nlinarith)⟩
  -- the reference at the two heights
  have R : Ref H ((p - 1) ^ 2 - 1) (central p) (1 / (p : ℝ)) :=
    central_ref hp3 (by nlinarith) (by linarith) (by rw [hH]; nlinarith) (by rw [hH]; nlinarith)
      (by rw [hH]; nlinarith)
  have R' : Ref H' ((p - 1) ^ 2 - 1) (central p) (1 / (p : ℝ)) :=
    central_ref hp3 (by nlinarith) (by linarith) (by rw [hH']; nlinarith) (by rw [hH']; nlinarith)
      (by rw [hH']; nlinarith)
  -- descending levels at the smaller height, all with the margin `1/(p-1)`
  have hD : Desc H' ((p - 1) ^ 2 - 1) (central p) (1 / (p : ℝ)) := by
    have hp1 : (0 : ℝ) < p - 1 := by linarith
    refine ⟨1 / (p - 1), by positivity, fun n => ⟨max n 2, le_max_left _ _, ?_, ?_⟩⟩
    · rw [central_of_two_le p (le_max_right _ _)]; linarith
    · have e1 : ∀ i : ℕ, (((H' : ℤ) : ℝ) - (central p (max n 2 + 1 + i) : ℝ)) * (1 / (p : ℝ)) ^ (i + 1) =
          (p : ℝ) * (1 / (p : ℝ)) ^ (i + 1) := fun i => by
        rw [central_of_two_le p (by have := le_max_right n 2; omega), hH']
        push_cast
        ring
      simp only [e1]
      rw [tsum_central hp3]
      refine le_of_eq ?_
      field_simp <;> ring
  have hHH : H' ≤ H := by
    have : (H' : ℤ) ≤ H := by rw [hH, hH']; nlinarith
    exact_mod_cast this
  obtain ⟨K, L, z, c, N, M, hK, hL, hd, hc, hb, hzK, hi, hN2, hNM, c1, c2, c3, -, hz0⟩ :=
    R.desc_point hHH R' hD hε
  have hc0 : c 0 = 1 := by rw [c1 0 (by omega)]; rfl
  refine ⟨z, K, L, ⟨hi, M, c, by omega, ?_, fun j hj hjM => ?_, ?_⟩, hzK, hK, hL, hd, hc, hb⟩
  · rw [c3 M hNM, hH']; nlinarith
  · rcases lt_trichotomy j N with h | h | h
    · rw [c1 j h]
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · obtain rfl : j = 1 := by omega
        exact Or.inl rfl
      · rw [central_of_two_le p h2]; simp
    · rw [h, c2, central_of_two_le p hN2]; simp
    · rw [c3 j h, hH']; simp
  · rw [← val_cut hc0]; exact hz0

/-- **Ascending levels.** At the height `p(p-1) - 1` the point `1/p` lies in arbitrarily small clopen parts of
the core, and the nonreal zeros of the series
`1 - (2p-1)z + A(z² + ⋯ + z^(N-1)) + (A+1)z^N + A(z^(N+1) + ⋯ + z^M)` approach it. -/
theorem approach_asc {p : ℤ} (hp : 3 ≤ p) (hH : (H : ℤ) = p * (p - 1) - 1) :
    Approach {-(2 * p - 1), (p - 1) ^ 2, (p - 1) ^ 2 + 1} H (1 / (p : ℝ)) ∧
      SmallPartsAt H ((1 / (p : ℝ) : ℝ) : ℂ) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have R : Ref H ((p - 1) * (p - 2)) (central p) (1 / (p : ℝ)) :=
    central_ref hp (by nlinarith) (by nlinarith) (by rw [hH]; nlinarith) (by rw [hH]; nlinarith)
      (by rw [hH]; nlinarith)
  have hA : Asc H ((p - 1) * (p - 2)) (central p) (1 / (p : ℝ)) := by
    refine fun n => ⟨max n 2, le_max_left _ _, ?_, ?_⟩
    · rw [central_of_two_le p (le_max_right _ _), hH]; nlinarith
    · have e1 : ∀ i : ℕ, ((central p (max n 2 + 1 + i) : ℝ) - (((p - 1) * (p - 2) : ℤ) : ℝ)) *
          (1 / (p : ℝ)) ^ (i + 1) = ((p : ℝ) - 1) * (1 / (p : ℝ)) ^ (i + 1) := fun i => by
        rw [central_of_two_le p (by have := le_max_right n 2; omega)]
        push_cast
        ring
      simp only [e1]
      rw [tsum_central hp, div_self (by linarith)]
  have hsmall : SmallPartsAt H ((1 / (p : ℝ) : ℝ) : ℂ) := fun ε hε => R.small_clopen_asc hA hε
  refine ⟨fun ε hε => ?_, hsmall⟩
  obtain ⟨K, L, hK, hL, hdisj, hcov, hKb, htK, -⟩ := hsmall ε hε
  obtain ⟨δ, hδ, hδL⟩ := Metric.isOpen_iff.1 hL.isOpen_compl _ (Set.disjoint_left.1 hdisj htK)
  obtain ⟨ρ, P⟩ := R.exists_radius
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e < δ ∧ e ≤ ρ :=
    ⟨min (δ / 2) ρ, lt_min (by linarith) P.pos, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨n₁, hn₁⟩ := R.exists_nonreal_cut P he0 he2
  obtain ⟨N, hN1, hN2⟩ : ∃ N, n₁ ≤ N ∧ 2 ≤ N := ⟨max n₁ 2, le_max_left _ _, le_max_right _ _⟩
  -- raise the digit of degree `N` by one
  set c : ℕ → ℤ := fun i => if i = N then (p - 1) ^ 2 + 1 else central p i with hc
  have c1 : ∀ i, i ≠ N → c i = central p i := fun i hi => by simp [hc, hi]
  have c2 : c N = (p - 1) ^ 2 + 1 := by simp [hc]
  have hcB : Bdd H c := fun i => by
    by_cases h : i = N
    · rw [h, c2, abs_of_nonneg (by positivity), hH]; nlinarith
    · rw [c1 i h]; exact R.bdd i
  have hpos : ∀ s : ℝ, |s - 1 / (p : ℝ)| ≤ e → 0 < rval c s := by
    intro s hs
    obtain ⟨h0, h1⟩ := P.real (hs.trans he2)
    have h3 := rval_sub_shift hcB R.bdd (k := N) (fun i hi => c1 i hi.ne) h0 h1
    have h4 := P.nonneg R.bdd R.a0_pos (z := ((1 / (p : ℝ) : ℝ) : ℂ)) (by simpa using P.pos.le) R.qual
      (hs.trans he2)
    have h5 : rval (fun i => c (i + N) - central p (i + N)) s = 1 := by
      rw [rval_cons (hcB.sub_shift R.bdd N) h0 h1]
      have e2 : ∀ i : ℕ, ((c (i + 1 + N) - central p (i + 1 + N) : ℤ) : ℝ) * s ^ (i + 1) = 0 := fun i => by
        rw [c1 _ (by omega)]; simp
      simp only [e2, tsum_zero, add_zero, zero_add, c2, central_of_two_le p hN2]
      push_cast; ring
    rw [h5, mul_one] at h3
    have : 0 < s ^ N := by positivity
    linarith
  obtain ⟨n₂, hn₂⟩ := hn₁ c (fun i hi => c1 i (by omega)) hcB hpos
  obtain ⟨M, hM1, hM2⟩ : ∃ M, n₂ ≤ M ∧ N + 1 ≤ M := ⟨max n₂ (N + 1), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨z, hi, hz, hz0⟩ := hn₂ M hM1
  have hc0 : c 0 = 1 := by rw [c1 0 (by omega)]; rfl
  have hzS : z ∈ nonrealZeros {-(2 * p - 1), (p - 1) ^ 2, (p - 1) ^ 2 + 1} := by
    refine ⟨hi, M, c, by omega, ?_, fun j hj hjM => ?_, ?_⟩
    · rw [c1 M (by omega), central_of_two_le p (by omega)]
      have : 0 < (p - 1) ^ 2 := by nlinarith
      omega
    · by_cases h : j = N
      · rw [h, c2]; simp
      · rw [c1 j h]
        rcases Nat.lt_or_ge j 2 with h2 | h2
        · obtain rfl : j = 1 := by omega
          exact Or.inl rfl
        · rw [central_of_two_le p h2]; simp
    · rw [← val_cut hc0]; exact hz0
  have hzC : z ∈ Spec.C H := by
    refine CS_subset (S := {-(2 * p - 1), (p - 1) ^ 2, (p - 1) ^ 2 + 1}) ?_ ?_ (subset_closure hzS)
    · have : (1 : ℤ) ≤ H := by rw [hH]; nlinarith
      exact_mod_cast this
    · rintro x (rfl | rfl | rfl) <;> rw [hH] <;> constructor <;> nlinarith
  refine ⟨z, K, L, hzS, ?_, hK, hL, hdisj, hcov, hKb⟩
  refine (hcov hzC).resolve_right fun h => ?_
  refine hδL ?_ h
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt hz he1

end

end Pronic.Cascade

namespace Pronic

open Cascade

/-- **Corollary 4.7** (persistence under changes of alphabet). -/
theorem corollary_4_7 : Spec.SparseAlphabets := by
  intro p
  have ecast : ((1 / (p : ℝ) : ℝ) : ℂ) = 1 / p := by push_cast; ring
  constructor
  · intro hp
    obtain ⟨H, hH⟩ : ∃ H : ℕ, (H : ℤ) = p * (p - 1) - 1 :=
      ⟨(p * (p - 1) - 1).toNat, Int.toNat_of_nonneg (by nlinarith)⟩
    have hH1 : 1 ≤ H := by
      have : (1 : ℤ) ≤ H := by rw [hH]; nlinarith
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := approach_asc hp hH
    rw [← hH, ← ecast]
    refine ⟨h1.persistent hH1, fun S h3 h4 => singleton_of_small fun ε hε => ?_⟩
    obtain ⟨K, L, hK, hL, hd, hc, hb, htK, -⟩ := h2 ε hε
    exact ⟨K, L, hK, hL, hd, (CS_subset hH1 h4).trans hc, hb, htK, h1.mem h3⟩
  · intro hp
    obtain ⟨H, hH⟩ : ∃ H : ℕ, (H : ℤ) = p ^ 2 - 3 :=
      ⟨(p ^ 2 - 3).toNat, Int.toNat_of_nonneg (by nlinarith)⟩
    have hH1 : 1 ≤ H := by
      have : (1 : ℤ) ≤ H := by rw [hH]; nlinarith
      exact_mod_cast this
    rw [← hH, ← ecast]
    exact (approach_desc hp hH).persistent hH1

end Pronic
