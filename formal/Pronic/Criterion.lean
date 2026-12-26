import Pronic.DoubleZeros
import Pronic.MainResults

/-!
# The separation criterion as it is printed (Propositions 4.4 and 7.2)

`Ref` and `LiveAt` are the forms of the hypotheses that the other files use, at one height. Here the definition of
the paper, `Spec.Live`, with a range `h₀, …, H` of heights is translated into them (`Live.ref`, `Live.liveAt`), and
the criterion is proved with components that are nested as the height increases (`proposition_4_4`).

The lowest digit `m` of a live series is positive: by Lemma 2.6, `(t⁻¹ - 1)² ≤ H`, and the second of the three
inequalities says `H - m < (t⁻¹ - 1)²`.

`corollary_4_5_live` and `theorem_4_6` say for which heights the series `f_p = (1 - pz)²/(1 - z)` is live at `1/p`,
as in Corollary 4.5 and Theorem 4.6. (The other statement of Corollary 4.5, that `±p, ±1/p` belong to the component of
the unit circle, is a part of Theorem B.)
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Filter Topology Set

namespace Pronic

open Cascade

variable {a : ℕ → ℤ} {t : ℝ} {m : ℤ} {h₀ h H : ℕ} {w : ℂ}

theorem Spec.Live.one_le (L : Spec.Live a t m h₀ H) : 1 ≤ h₀ := by
  have h1 := L.m_nonneg
  have h2 := L.m_lt
  omega

theorem Spec.Live.double (L : Spec.Live a t m h₀ H) :
    Bdd h₀ (cons1 a) ∧ rval (cons1 a) t = 0 ∧ rder (cons1 a) t = 0 := by
  have hb := bdd_cons1 L.one_le L.admissible
  exact ⟨hb, (Q_ofReal L.pos.ne').1 ((double_iff_Q hb rfl L.pos L.lt_one).1 ⟨L.value, L.deriv⟩)⟩

/-- The hypotheses at one height `h` between `h₀` and `H`, in the form of `Ref`. -/
theorem Spec.Live.ref (L : Spec.Live a t m h₀ H) (h1 : h₀ ≤ h) (h2 : h ≤ H) : Ref h m (cons1 a) t := by
  obtain ⟨hb, hv, hd⟩ := L.double
  have h0 := L.pos
  have h01 := L.lt_one
  have hpos : 0 < 1 - t := by linarith
  have hhH : (h : ℝ) ≤ H := by exact_mod_cast h2
  have hmh : (m : ℝ) < h := by exact_mod_cast (L.m_lt.trans_le (by exact_mod_cast h1))
  have e1 : t⁻¹ - 1 = (1 - t) / t := by field_simp
  have hx : 0 < t⁻¹ - 1 := by rw [e1]; positivity
  -- the inequalities at the height `h`
  have i1 : ((h : ℝ) - m) / (t⁻¹ - 1) < 2 := by
    refine lt_of_le_of_lt ?_ L.ineq₁
    gcongr
  have i2 : ((h : ℝ) - m) / (t⁻¹ - 1) ^ 2 < 1 := by
    refine lt_of_le_of_lt ?_ (by linarith [L.ineq₂] : ((H : ℝ) - m) / (t⁻¹ - 1) ^ 2 < 1)
    gcongr
  have i3 : 0 < 2 * t⁻¹ - ((h : ℝ) - m) - 2 * h / (t⁻¹ - 1) ^ 2 := by
    refine lt_of_lt_of_le L.ineq₃ ?_
    have : 2 * (h : ℝ) / (t⁻¹ - 1) ^ 2 ≤ 2 * H / (t⁻¹ - 1) ^ 2 := by gcongr
    linarith
  have hb' : Bdd h (cons1 a) := fun n => (hb n).trans (by exact_mod_cast h1)
  refine
    { m1 := ?_
      mh := by exact_mod_cast hmh.le
      a0 := rfl
      a1 := hb' 1
      dig := fun j hj => ?_
      t0 := h0
      t1 := h01
      zero := hv
      der := hd
      I1 := ?_
      I2 := ?_
      I3 := ?_ }
  · -- the lowest digit is positive
    have h3 := (inv_le_of_double hb' rfl h0 h01 hv hd).1
    rw [div_lt_one (by positivity)] at i2
    have h4 : (0 : ℝ) < m := by linarith
    have h5 : (0 : ℤ) < m := by exact_mod_cast h4
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact ⟨L.low k (by omega), (abs_le.1 (hb' (k + 1))).2⟩
  · have e : ((h - m : ℤ) : ℝ) * t / (1 - t) = ((h : ℝ) - m) / (t⁻¹ - 1) := by
      rw [e1]; push_cast; field_simp
    rw [e]; exact i1
  · have e : ((h - m : ℤ) : ℝ) * t ^ 2 / (1 - t) ^ 2 = ((h : ℝ) - m) / (t⁻¹ - 1) ^ 2 := by
      rw [e1]; push_cast; field_simp
    rw [e]; exact i2
  · have e : 2 - ((h - m : ℤ) : ℝ) * t - ((2 * h : ℤ) : ℝ) * t ^ 3 / (1 - t) ^ 2 =
        t * (2 * t⁻¹ - ((h : ℝ) - m) - 2 * h / (t⁻¹ - 1) ^ 2) := by
      rw [e1]; push_cast; field_simp <;> ring
    rw [e]; exact mul_pos h0 i3

theorem Spec.CondA.desc (hA : Spec.CondA a t m h₀) (hb : Bdd h₀ (cons1 a)) (h0 : 0 < t) (h1 : t < 1)
    (hh : h₀ ≤ h) : Desc h m (cons1 a) t := by
  obtain ⟨η, hη, hinf⟩ := hA
  refine ⟨η, hη, fun n => ?_⟩
  obtain ⟨k, ⟨hk1, hk2, hk3⟩, hk⟩ := hinf.exists_gt n
  refine ⟨k + 1, by omega, hk2, hk3.trans ?_⟩
  have e : ∀ j, cons1 a (k + 1 + 1 + j) = a (k + 1 + j) := fun j => by
    rw [show k + 1 + 1 + j = (k + 1 + j) + 1 by ring]; rfl
  have hs : ∀ x : ℕ, h₀ ≤ x → Summable fun j : ℕ => ((x : ℝ) - a (k + 1 + j)) * t ^ (j + 1) := fun x hx => by
    refine Summable.of_norm_bounded (g := fun j : ℕ => ((x : ℝ) + h₀) * t * t ^ j)
      ((summable_geometric_of_lt_one h0.le h1).mul_left _) fun j => ?_
    have h2 := abs_le.1 (abs_coeff_le hb (k + 1 + j + 1))
    have h3 : (cons1 a (k + 1 + j + 1) : ℝ) = a (k + 1 + j) := rfl
    rw [h3] at h2
    have hx' : (h₀ : ℝ) ≤ x := by exact_mod_cast hx
    have h4 : (((h₀ : ℕ) : ℤ) : ℝ) = (h₀ : ℝ) := by push_cast; ring
    rw [h4] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0.le (j + 1)),
      abs_of_nonneg (by linarith [h2.2] : (0 : ℝ) ≤ (x : ℝ) - a (k + 1 + j)), pow_succ]
    have h5 : (x : ℝ) - a (k + 1 + j) ≤ (x : ℝ) + h₀ := by linarith [h2.1]
    calc ((x : ℝ) - a (k + 1 + j)) * (t ^ j * t) ≤ ((x : ℝ) + h₀) * (t ^ j * t) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have h2 : ∑' i : ℕ, (((h : ℤ) : ℝ) - cons1 a (k + 1 + 1 + i)) * t ^ (i + 1) =
      ∑' j : ℕ, ((h : ℝ) - a (k + 1 + j)) * t ^ (j + 1) :=
    tsum_congr fun j => by rw [e]; push_cast; ring
  rw [h2]
  refine (hs h₀ le_rfl).tsum_le_tsum (fun j => ?_) (hs h hh)
  have : (h₀ : ℝ) ≤ h := by exact_mod_cast hh
  gcongr

theorem Spec.CondB.asc (hB : Spec.CondB a t m h₀) (hh : h₀ ≤ h) : Asc h m (cons1 a) t := by
  intro n
  obtain ⟨k, ⟨hk1, hk2, hk3⟩, hk⟩ := Set.Infinite.exists_gt hB n
  refine ⟨k + 1, by omega, hk2.trans_le (by exact_mod_cast hh), hk3.trans (le_of_eq ?_)⟩
  refine tsum_congr fun j => ?_
  rw [show k + 1 + 1 + j = (k + 1 + j) + 1 by ring]
  rfl

/-- A live series is a live reference at each of its heights. -/
theorem Spec.Live.liveAt (L : Spec.Live a t m h₀ H) (h1 : h₀ ≤ h) (h2 : h ≤ H) : LiveAt h t :=
  ⟨m, cons1 a, L.ref h1 h2, L.cond.imp (fun hA => hA.desc L.double.1 L.pos L.lt_one h1) fun hB => hB.asc h1⟩

/-- Conversely, a live reference at the height `h` is a live series at this height. -/
theorem Cascade.LiveAt.live (hL : LiveAt h t) : ∃ (a : ℕ → ℤ) (m : ℤ), Spec.Live a t m h h := by
  obtain ⟨m, c, R, hc⟩ := hL
  have h0 := R.t0
  have h1 := R.t1
  have hb := R.bdd
  have hpos : 0 < 1 - t := by linarith
  have e1 : t⁻¹ - 1 = (1 - t) / t := by field_simp
  have hd := (double_iff_Q hb R.a0 h0 h1).2 R.qual
  -- infinitely many degrees `N` give infinitely many indices `N - 1`
  have hinf : ∀ P : ℕ → Prop, (∀ n, ∃ N, n ≤ N ∧ P N) → {k : ℕ | 1 ≤ k ∧ P (k + 1)}.Infinite := fun P hP => by
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨N, hN, hPN⟩ := hP (n + 2)
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    exact ⟨k, ⟨by omega, hPN⟩, by omega⟩
  have hidx : ∀ k j : ℕ, k + 1 + 1 + j = k + 1 + j + 1 := fun k j => by ring
  have hmh : m < h := by
    rcases hc with hD | hlev
    · obtain ⟨η, -, hlev⟩ := hD
      obtain ⟨N, hN, h2, -⟩ := hlev 2
      exact h2.trans_le (R.dig N hN).2
    · obtain ⟨N, hN, h2, -⟩ := hlev 2
      exact (R.dig N hN).1.trans_lt h2
  refine ⟨fun k => c (k + 1), m, by have := R.m1; omega, hmh, le_rfl, fun k => hb (k + 1),
    fun k hk => (R.dig (k + 1) (by omega)).1, h0, h1, hd.1, hd.2, ?_, ?_, ?_, hc.imp ?_ fun hB => ?_⟩
  · have e : ((h : ℝ) - m) / (t⁻¹ - 1) = ((h - m : ℤ) : ℝ) * t / (1 - t) := by
      rw [e1]; push_cast; field_simp
    rw [e]; exact R.I1
  · have e : ((h : ℝ) - m) / (t⁻¹ - 1) ^ 2 = ((h - m : ℤ) : ℝ) * t ^ 2 / (1 - t) ^ 2 := by
      rw [e1]; push_cast; field_simp
    rw [e, sub_pos]; exact R.I2
  · have e : 2 - ((h - m : ℤ) : ℝ) * t - ((2 * h : ℤ) : ℝ) * t ^ 3 / (1 - t) ^ 2 =
        t * (2 * t⁻¹ - ((h : ℝ) - m) - 2 * h / (t⁻¹ - 1) ^ 2) := by
      rw [e1]; push_cast; field_simp <;> ring
    have h3 := R.I3
    rw [e] at h3
    exact (mul_pos_iff_of_pos_left h0).1 h3
  · rintro ⟨η, hη, hlev⟩
    refine ⟨η, hη, (hinf _ hlev).mono ?_⟩
    rintro k ⟨hk, h2, h3⟩
    refine ⟨hk, h2, h3.trans (le_of_eq (tsum_congr fun j => ?_))⟩
    rw [hidx]
    push_cast
    ring
  · refine (hinf _ hB).mono ?_
    rintro k ⟨hk, h2, h3⟩
    refine ⟨hk, h2, h3.trans (le_of_eq (tsum_congr fun j => ?_))⟩
    rw [hidx]

/-- **Propositions 6.7, 6.8 and 6.9** together: at the heights `q² - 2`, `q² - 1` and `q²`, `q ≥ 3`, some series is
live at a point between `1/(q+1)` and `1/q`. (By the proofs, its coefficients are those of Definition 6.1.) -/
theorem exists_live_square_adjacent {q k : ℕ} (hq : 3 ≤ q) (hk : k ≤ 2) :
    ∃ (a : ℕ → ℤ) (t : ℝ) (m : ℤ), 1 / ((q : ℝ) + 1) < t ∧ t < 1 / (q : ℝ) ∧
      Spec.Live a t m (q ^ 2 - 2 + k) (q ^ 2 - 2 + k) := by
  obtain ⟨t, h1, h2, hL⟩ := square_anchor q k hq hk
  obtain ⟨a, m, h3⟩ := hL.live
  exact ⟨a, t, m, h1, h2, h3⟩

/-! ### Clopen parts of the largest core that meet the smallest one -/

/-- Arbitrarily small clopen parts of `𝒞_H` next to `w` that contain points of `𝒞_{h₀}`. -/
def SmallParts₂ (h₀ H : ℕ) (w : ℂ) : Prop := ∀ ε > 0, ∃ K L : Set ℂ, IsClosed K ∧ IsClosed L ∧
  Disjoint K L ∧ Spec.C H ⊆ K ∪ L ∧ K ⊆ Metric.ball w ε ∧ (K ∩ Spec.C h₀).Nonempty

theorem Spec.Live.parts (L : Spec.Live a t m h₀ H) : SmallParts₂ h₀ H t := by
  intro ε hε
  obtain ⟨hb, -, -⟩ := L.double
  have R := L.ref L.le le_rfl
  have R' := L.ref le_rfl L.le
  rcases L.cond with hA | hB
  · obtain ⟨K, L', z, c, N, M, h1, h2, h3, h4, h5, h6, hi, hN2, hNM, c1, -, -, hcB, hz0⟩ :=
      R.desc_point L.le R' (hA.desc hb L.pos L.lt_one le_rfl) hε
    refine ⟨K, L', h1, h2, h3, h4, h5, z, h6, subset_closure ⟨?_, hi⟩⟩
    refine root_of_seq (hcB.cut M) ?_ (M := M) (fun i hi => cut_of_lt c hi) hz0
    rw [cut_of_le c (Nat.zero_le _), c1 0 (by omega)]
    exact R'.a0_pos
  · obtain ⟨K, L', h1, h2, h3, h4, h5, h6, -⟩ := R.small_clopen_asc (hB.asc L.le) hε
    obtain ⟨-, -, -, -, -, -, -, -, h7⟩ := R'.small_clopen_asc (hB.asc le_rfl) hε
    exact ⟨K, L', h1, h2, h3, h4, h5, t, h6, h7⟩

theorem SmallParts₂.neg (h : SmallParts₂ h₀ H w) : SmallParts₂ h₀ H (-w) := fun ε hε => by
  obtain ⟨K, L, h1, h2, h3, h4, h5, z, h6, h7⟩ := h ε hε
  obtain ⟨K', L', k1, k2, k3, k4, k5, k6⟩ := parts_neg (fun z hz => C_neg hz) h1 h2 h3 h4 h5
  exact ⟨K', L', k1, k2, k3, k4, k5, -z, k6 z h6, C_neg h7⟩

theorem SmallParts₂.inv (h : SmallParts₂ h₀ H w) (hw : w ≠ 0) : SmallParts₂ h₀ H w⁻¹ := fun ε hε => by
  obtain ⟨δ, hδ, hδ'⟩ := parts_inv hw (fun z hz h0 => C_inv (h := H) hz h0) hε
  obtain ⟨K, L, h1, h2, h3, h4, h5, z, h6, h7⟩ := h δ hδ
  obtain ⟨K', L', k1, k2, k3, k4, k5, k6⟩ := hδ' K L h1 h2 h3 h4 h5
  have hz0 : z ≠ 0 := fun h0 =>
    ArithmeticTopology.Classification.zero_not_mem_core (Int.natCast_nonneg h₀) (h0 ▸ h7)
  exact ⟨K', L', k1, k2, k3, k4, k5, z⁻¹, k6 z h6, C_inv h7 hz0⟩

theorem SmallParts₂.four (h : SmallParts₂ h₀ H w) (hw : w ≠ 0) : ∀ v ∈ Spec.fourPoints w, SmallParts₂ h₀ H v := by
  intro v hv
  simp only [Spec.fourPoints, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact h
  · exact h.neg
  · exact h.inv hw
  · exact (h.inv hw).neg

/-- In each part one can choose an interior point of `𝒞_{h₀}` different from `w`. -/
theorem SmallParts₂.point (h : SmallParts₂ h₀ H w) (hh : 1 ≤ h₀) (hH : h₀ ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℂ) (K L : Set ℂ), z ≠ w ∧ z ∈ interior (Spec.C h₀) ∧ z ∈ K ∧ IsClosed K ∧ IsClosed L ∧
      Disjoint K L ∧ Spec.C H ⊆ K ∪ L ∧ K ⊆ Metric.ball w ε := by
  obtain ⟨K, L, h1, h2, h3, h4, h5, x, hxK, hxC⟩ := h ε hε
  have hxL : x ∈ Lᶜ := fun h => Set.disjoint_left.1 h3 hxK h
  -- the interior of `𝒞_{h₀}` is dense in it, and removing one point keeps it dense
  have hd : Spec.C h₀ ⊆ closure (interior (Spec.C h₀) ∩ {w}ᶜ) :=
    (denseInterior h₀ hh).trans (closure_minimal
      ((dense_compl_singleton w).open_subset_closure_inter isOpen_interior) isClosed_closure)
  obtain ⟨z, hzL, hzi, hzw⟩ := mem_closure_iff.1 (hd hxC) _ h2.isOpen_compl hxL
  exact ⟨z, K, L, hzw, hzi, (h4 (C_mono hH (interior_subset hzi))).resolve_right hzL, h1, h2, h3, h4, h5⟩

theorem SmallParts₂.nested (h : SmallParts₂ h₀ H w) (hh : 1 ≤ h₀) (hH : h₀ ≤ H) :
    Spec.NestedComponents h₀ H w := by
  have key : ∀ ε : ℝ, 0 < ε → ∃ (z : ℂ) (K L : Set ℂ), z ≠ w ∧ z ∈ interior (Spec.C h₀) ∧ z ∈ K ∧ IsClosed K ∧
      IsClosed L ∧ Disjoint K L ∧ Spec.C H ⊆ K ∪ L ∧ K ⊆ Metric.ball w ε := fun ε hε => h.point hh hH hε
  choose! Z K L hne hZi hZK hK hL hd hc hb using key
  have hpos : ∀ e : ℝ, 0 < e → 0 < dist (Z e) w := fun e he => dist_pos.2 (hne e he)
  obtain ⟨e, epos, etend, eanti⟩ := exists_radii (fun e => dist (Z e) w) hpos
  have hmem : ∀ n x, h₀ ≤ x → Z (e n) ∈ Spec.C x := fun n x hx => C_mono hx (interior_subset (hZi _ (epos n)))
  have hcomp : ∀ n x, h₀ ≤ x → x ≤ H → connectedComponentIn (Spec.C x) (Z (e n)) ⊆ Metric.ball w (e n) :=
    fun n x hx hx' => (component_subset (hK _ (epos n)) (hL _ (epos n)) (hd _ (epos n))
      ((C_mono hx').trans (hc _ (epos n))) (hmem n x hx) (hZK _ (epos n))).trans (hb _ (epos n))
  refine ⟨fun n x => connectedComponentIn (Spec.C x) (Z (e n)), e, etend, fun n x hx hx' =>
    ⟨⟨_, hmem n x hx, rfl⟩, ?_, hcomp n x hx hx'⟩, fun x hx hx' => ?_, fun n x x' _ hxx _ =>
    connectedComponentIn_mono _ (C_mono hxx)⟩
  · -- a ball around the chosen point lies in the component
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ (hZi _ (epos n))
    refine ⟨Z (e n), interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hδ)⟩
    exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hδ)
      (hball.trans (interior_subset.trans (C_mono hx)))
  · have key : ∀ n k, n < k →
        connectedComponentIn (Spec.C x) (Z (e n)) ≠ connectedComponentIn (Spec.C x) (Z (e k)) := by
      intro n k hnk heq
      have h2 : Z (e n) ∈ Metric.ball w (e k) := hcomp k x hx hx' (heq ▸ mem_connectedComponentIn (hmem n x hx))
      rw [Metric.mem_ball] at h2
      exact absurd (h2.trans_le (eanti n k hnk)) (lt_irrefl _)
    intro n k hnk
    rcases lt_trichotomy n k with h' | h' | h'
    · exact absurd hnk (key n k h')
    · exact h'
    · exact absurd hnk.symm (key k n h')

/-- **Proposition 4.4** (separation criterion). -/
theorem proposition_4_4 : Spec.SeparationCriterion := by
  intro a t m h₀ H L
  have hh := L.one_le
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast L.pos.ne'
  refine ⟨(L.liveAt le_rfl L.le).mem_A hh, fun w hw => (L.parts.four ht w hw).nested hh L.le,
    fun h h1 h2 w hw => ?_, fun hB h h1 h2 w hw => ?_⟩
  · have h3 := (L.liveAt h1 h2).smallParts.four ht w hw
    obtain ⟨s, rfl⟩ := fourPoints_real hw
    exact h3.accumulate.2
  · have h3 : SmallPartsAt h t := fun ε hε => (L.ref h1 h2).small_clopen_asc (hB.asc h1) hε
    exact singleton_of_small (h3.four ht w hw)

/-- **Proposition 7.2.** If a series is live at `t` at the height `h`, then infinitely many components of each of
the sets `𝒟_h`, `𝒜_h`, `Δ_h`, `(0,1) ∖ 𝒟_h` and `(0,1) ∖ 𝒜_h` accumulate at `t`. -/
theorem proposition_7_2 (L : Spec.Live a t m h h) :
    ComponentsAccumulateR (Spec.D h) t ∧ ComponentsAccumulateR (Spec.A h) t ∧
      ComponentsAccumulateR (Spec.Delta h) t ∧ ComponentsAccumulateR (Ioo 0 1 \ Spec.D h) t ∧
      ComponentsAccumulateR (Ioo 0 1 \ Spec.A h) t := by
  have hL := L.liveAt le_rfl le_rfl
  obtain ⟨h1, h2, h3⟩ := hL.accumulateR L.one_le
  obtain ⟨h4, h5⟩ := hL.accumulateA L.one_le
  exact ⟨h1, h4, h3, h2, h5⟩

/-! ### The series `f_p` on both sides of a pronic height -/

/-- The coefficients of `f_p = (1 - pz)²/(1 - z) = 1 - (2p-1) z + (p-1)² (z² + z³ + ⋯)`; the coefficient of
`z^(k+1)` is `fCoeff p k`. -/
def fCoeff (p : ℤ) (k : ℕ) : ℤ := if k = 0 then -(2 * p - 1) else (p - 1) ^ 2

theorem cons1_fCoeff (p : ℤ) : cons1 (fCoeff p) = central p := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => rfl

theorem fCoeff_of_pos (p : ℤ) {k : ℕ} (hk : 1 ≤ k) : fCoeff p k = (p - 1) ^ 2 := by
  simp [fCoeff, Nat.one_le_iff_ne_zero.1 hk]

theorem tsum_fCoeff {p : ℤ} (hp : 3 ≤ p) (x : ℝ) :
    ∑' j : ℕ, x * (1 / (p : ℝ)) ^ (j + 1) = x / (p - 1) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < p := by linarith
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : 1 / (p : ℝ) < 1 := by rw [div_lt_one h1]; linarith
  have e : (1 : ℝ) - 1 / p = (p - 1) / p := by field_simp
  rw [tsum_mul_left, tsum_succ_pow (by positivity) h3, e]
  field_simp

/-- What the two cases have in common. The heights are given as integers, to avoid subtraction in `ℕ`. -/
theorem fCoeff_live {p : ℤ} (hp : 3 ≤ p) (h1 : (p - 1) ^ 2 + 1 ≤ h₀) (h2 : h₀ ≤ H) (hm : 0 ≤ m)
    (hm1 : m ≤ (p - 1) ^ 2) (hl : (H : ℤ) - m = 2 * p - 3) (hH : 2 * (H : ℤ) < 3 * (p - 1) ^ 2)
    (hc : Spec.CondA (fCoeff p) (1 / (p : ℝ)) m h₀ ∨ Spec.CondB (fCoeff p) (1 / (p : ℝ)) m h₀) :
    Spec.Live (fCoeff p) (1 / (p : ℝ)) m h₀ H := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < 1 / (p : ℝ) := by positivity
  have h01 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hb : Bdd h₀ (cons1 (fCoeff p)) := by rw [cons1_fCoeff]; exact central_bdd hp h1
  have hQ : Q (cons1 (fCoeff p)) ((1 / (p : ℝ) : ℝ) : ℂ) := by
    rw [cons1_fCoeff, Q_ofReal h0.ne']; exact central_zero hp
  obtain ⟨hv, hd⟩ := (double_iff_Q hb rfl h0 h01).2 hQ
  have hpos : (0 : ℝ) < p - 1 := by linarith
  have e1 : (1 / (p : ℝ))⁻¹ - 1 = p - 1 := by rw [one_div, inv_inv]
  have hl' : (H : ℝ) - m = 2 * p - 3 := by exact_mod_cast hl
  have hH' : 2 * (H : ℝ) < 3 * ((p : ℝ) - 1) ^ 2 := by exact_mod_cast hH
  refine ⟨hm, by omega, h2, fun k => hb (k + 1), fun k hk => by rw [fCoeff_of_pos p hk]; exact hm1, h0, h01,
    hv, hd, ?_, ?_, ?_, hc⟩
  · rw [e1, hl', div_lt_iff₀ hpos]; linarith
  · rw [e1, hl', sub_pos, div_lt_one (by positivity)]; nlinarith
  · rw [e1, hl', one_div, inv_inv]
    have : 2 * (H : ℝ) / (p - 1) ^ 2 < 3 := by rw [div_lt_iff₀ (by positivity)]; exact hH'
    linarith

/-- **Corollary 4.5**, first statement: for `p ≥ 4` the series `f_p` is live at `1/p` for the heights
`p(p-1) + 1, …, p² - 3`, by condition (a). -/
theorem corollary_4_5_live {p : ℤ} (hp : 4 ≤ p) (h1 : (h₀ : ℤ) = p * (p - 1) + 1) (h2 : (H : ℤ) = p ^ 2 - 3) :
    Spec.Live (fCoeff p) (1 / (p : ℝ)) ((p - 1) ^ 2 - 1) h₀ H ∧
      Spec.CondA (fCoeff p) (1 / (p : ℝ)) ((p - 1) ^ 2 - 1) h₀ := by
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ) < p - 1 := by linarith
  have hA : Spec.CondA (fCoeff p) (1 / (p : ℝ)) ((p - 1) ^ 2 - 1) h₀ := by
    refine ⟨1 / (p - 1), by positivity, (Set.Ici_infinite (1 : ℕ)).mono fun k hk => ⟨hk, ?_, ?_⟩⟩
    · rw [fCoeff_of_pos p hk]; linarith
    · have e1 : ∀ j : ℕ, ((h₀ : ℝ) - fCoeff p (k + 1 + j)) * (1 / (p : ℝ)) ^ (j + 1) =
          (p : ℝ) * (1 / (p : ℝ)) ^ (j + 1) := fun j => by
        have h3 : (h₀ : ℝ) = p * (p - 1) + 1 := by exact_mod_cast h1
        rw [fCoeff_of_pos p (by omega), h3]
        push_cast
        ring
      simp only [e1]
      rw [tsum_fCoeff (by linarith)]
      refine le_of_eq ?_
      field_simp <;> ring
  refine ⟨fCoeff_live (by linarith) (by rw [h1]; nlinarith) ?_ (by nlinarith) (by linarith)
    (by rw [h2]; ring) (by rw [h2]; nlinarith) (Or.inl hA), hA⟩
  have : (h₀ : ℤ) ≤ H := by rw [h1, h2]; nlinarith
  exact_mod_cast this

/-- **Theorem 4.6.** For `p ≥ 3` the series `f_p` is live at `1/p` for the heights `(p-1)² + 1, …, p(p-1) - 1`, by
condition (b). At each of these heights the four points `±p, ±1/p` are singleton components of the core, at which
infinitely many components with nonempty planar interior accumulate. -/
theorem theorem_4_6 {p : ℤ} (hp : 3 ≤ p) (h1 : (h₀ : ℤ) = (p - 1) ^ 2 + 1) (h2 : (H : ℤ) = p * (p - 1) - 1) :
    (Spec.Live (fCoeff p) (1 / (p : ℝ)) ((p - 1) * (p - 2)) h₀ H ∧
      Spec.CondB (fCoeff p) (1 / (p : ℝ)) ((p - 1) * (p - 2)) h₀) ∧
    ∀ h, h₀ ≤ h → h ≤ H → ∀ w ∈ Spec.fourPoints (p : ℂ),
      connectedComponentIn (Spec.C h) w = {w} ∧ Spec.InteriorComponentsAccumulate (Spec.C h) w := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hB : Spec.CondB (fCoeff p) (1 / (p : ℝ)) ((p - 1) * (p - 2)) h₀ := by
    refine (Set.Ici_infinite (1 : ℕ)).mono fun k hk => ⟨hk, ?_, ?_⟩
    · rw [fCoeff_of_pos p hk, h1]; linarith
    · have e1 : ∀ j : ℕ, ((fCoeff p (k + 1 + j) : ℝ) - (((p - 1) * (p - 2) : ℤ) : ℝ)) * (1 / (p : ℝ)) ^ (j + 1) =
          ((p : ℝ) - 1) * (1 / (p : ℝ)) ^ (j + 1) := fun j => by
        rw [fCoeff_of_pos p (by omega)]
        push_cast
        ring
      simp only [e1]
      rw [tsum_fCoeff hp, div_self (by linarith)]
  have hle : h₀ ≤ H := by
    have : (h₀ : ℤ) ≤ H := by rw [h1, h2]; nlinarith
    exact_mod_cast this
  have L : Spec.Live (fCoeff p) (1 / (p : ℝ)) ((p - 1) * (p - 2)) h₀ H :=
    fCoeff_live hp (by rw [h1]) hle (by nlinarith) (by nlinarith) (by rw [h2]; ring) (by rw [h2]; nlinarith)
      (Or.inr hB)
  refine ⟨⟨L, hB⟩, fun h h3 h4 w hw => ?_⟩
  have e : Spec.fourPoints (p : ℂ) = Spec.fourPoints ((1 / (p : ℝ) : ℝ) : ℂ) := by
    rw [← fourPoints_inv]
    push_cast
    rw [one_div]
  rw [e] at hw
  obtain ⟨-, -, -, h5⟩ := proposition_4_4 _ _ _ _ _ L
  refine ⟨h5 hB h h3 h4 w hw, ?_⟩
  have h6 := (L.liveAt h3 h4).smallParts.four (by exact_mod_cast L.pos.ne') w hw
  obtain ⟨s, rfl⟩ := fourPoints_real hw
  exact h6.interior_accumulate denseInterior (L.one_le.trans h3)

end Pronic
