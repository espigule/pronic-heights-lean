import ArithmeticTopology.ReciprocalRoots
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Checked pieces and precise remaining obligations for the classification

The root sets in this file are the actual complex root sets defined in
`ReciprocalRoots`.  The topological separation and gluing statements below
are proved, not declared.  The complete analytic classification remains a
separate proposition; the conditional assembly theorem states all its inputs.
-/

noncomputable section
open Polynomial Set
open scoped NNReal

namespace ArithmeticTopology.Classification

/-- The target arithmetic family, with the integer-height convention of the paper. -/
def ConnectedHeight (h : ℤ) : Prop := ∃ q : ℕ, 2 ≤ q ∧ h = (q : ℤ) * ((q : ℤ) - 1)

/-- Integer coefficients yield the uniform Cauchy radius, without monicity. -/
theorem root_norm_lt_height_add_one {h : ℤ} (hh : 0 ≤ h) {z : ℂ}
    (hz : z ∈ rootSet h) : ‖z‖ < (h : ℝ) + 1 := by
  obtain ⟨p, hp, hb, hr⟩ := hz
  let f := Int.castRingHom ℂ
  have hinj : Function.Injective f := Int.cast_injective
  have hmap : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hroot : (p.map f).IsRoot z := by simpa [Polynomial.IsRoot, Polynomial.eval_map] using hr
  have hlead : 1 ≤ ‖(p.map f).leadingCoeff‖₊ := by
    rw [Polynomial.leadingCoeff_map' hinj]
    change (1 : ℝ) ≤ ‖(p.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp))
  let H : NNReal := ⟨(h : ℝ), by exact_mod_cast hh⟩
  have hcoeff (k : ℕ) : ‖(p.map f).coeff k‖₊ ≤ H := by
    rw [Polynomial.coeff_map]
    change ‖((p.coeff k : ℤ) : ℂ)‖ ≤ (h : ℝ)
    rw [Complex.norm_intCast]
    exact_mod_cast hb k
  have hbound : (p.map f).cauchyBound ≤ H + 1 := by
    unfold Polynomial.cauchyBound
    apply add_le_add_right
    exact (div_le_self (zero_le _) hlead).trans (Finset.sup_le fun k _ => hcoeff k)
  have hbnd := (hroot.norm_lt_cauchyBound hmap).trans_le hbound
  exact hbnd

/-- Every nonzero exact root has the reciprocal uniform lower bound. -/
theorem root_norm_lower {h : ℤ} (hh : 0 ≤ h) {z : ℂ}
    (hz : z ∈ rootSet h) (hz0 : z ≠ 0) : ((h : ℝ) + 1)⁻¹ ≤ ‖z‖ := by
  have hi := root_norm_lt_height_add_one hh (rootSet_inv_mem hz)
  rw [norm_inv] at hi
  have hpos : 0 < (h : ℝ) + 1 := by exact_mod_cast (show (0 : ℤ) < h + 1 by omega)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have ht := (inv_le_inv₀ hpos (inv_pos.mpr hzpos)).mpr hi.le
  simpa only [inv_inv] using ht

/-- The closed non-real core stays in the same compact radial annulus. -/
theorem core_norm_bounds {h : ℤ} (hh : 0 ≤ h) {z : ℂ}
    (hz : z ∈ coreClosure h) : ((h : ℝ) + 1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ (h : ℝ) + 1 := by
  have hsub : nonrealRootSet h ⊆ {w : ℂ | ((h : ℝ) + 1)⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ (h : ℝ) + 1} := by
    intro w hw
    have hw0 : w ≠ 0 := fun he => hw.2 (by simp [he])
    exact ⟨root_norm_lower hh hw.1 hw0, (root_norm_lt_height_add_one hh hw.1).le⟩
  exact closure_minimal hsub ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)) hz

/-- Zero is excluded from the actual core, independently of all continuation certificates. -/
theorem zero_not_mem_core {h : ℤ} (hh : 0 ≤ h) : (0 : ℂ) ∉ coreClosure h := by
  intro hz
  have hb := (core_norm_bounds hh hz).1
  have hpos : 0 < (h : ℝ) + 1 := by exact_mod_cast (show (0 : ℤ) < h + 1 by omega)
  exact (not_le_of_gt (inv_pos.mpr hpos)) (by simpa only [norm_zero] using hb)

/-- The polynomial X²+1 supplies an actual unit-circle core witness. -/
theorem I_mem_core {h : ℤ} (hh : 1 ≤ h) : Complex.I ∈ coreClosure h := by
  apply subset_closure
  refine ⟨?_, by simp⟩
  refine ⟨X ^ 2 + 1, ?_, ?_, ?_⟩
  · intro he
    have hc := congrArg (fun p : ℤ[X] => p.coeff 2) he
    norm_num [Polynomial.coeff_one] at hc
  · intro k
    by_cases hk0 : k = 0
    · subst k; simpa using hh
    by_cases hk2 : k = 2
    · subst k; simpa [Polynomial.coeff_one] using hh
    · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hk0, hk2]
      omega
  · simp

/-- The exterior core together with its unit-circle boundary. -/
def closedExteriorCore (h : ℤ) : Set ℂ := coreClosure h ∩ {z | 1 ≤ ‖z‖}

/-- Exact whole-plane decomposition, now proved for the actual polynomial-root core. -/
theorem core_eq_exterior_union_inverse {h : ℤ} (hh : 0 ≤ h) :
    coreClosure h = closedExteriorCore h ∪ (fun z : ℂ => z⁻¹) '' closedExteriorCore h := by
  ext z
  constructor
  · intro hz
    by_cases hn : 1 ≤ ‖z‖
    · exact Or.inl ⟨hz, hn⟩
    · right
      have hz0 : z ≠ 0 := fun he => zero_not_mem_core hh (he ▸ hz)
      refine ⟨z⁻¹, ⟨(coreClosure_inv_iff h z).mpr hz, ?_⟩, by simp⟩
      change 1 ≤ ‖z⁻¹‖
      rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr hz0)]
      exact (lt_of_not_ge hn).le
  · rintro (hz | ⟨w, hw, rfl⟩)
    · exact hz.1
    · exact (coreClosure_inv_iff h w).mpr hw.1

/-- Connectedness transfers from the closed exterior through the actual reciprocal symmetry. -/
theorem core_connected_of_closedExterior_connected {h : ℤ} (hh : 1 ≤ h)
    (hext : IsConnected (closedExteriorCore h)) : IsConnected (coreClosure h) := by
  have hi : Complex.I ∈ closedExteriorCore h := ⟨I_mem_core hh, by simp⟩
  have hinv : ContinuousOn (fun z : ℂ => z⁻¹) (closedExteriorCore h) :=
    continuousOn_id.inv₀ fun z hz he => zero_not_mem_core (h := h) (by omega) ((show z = 0 from he) ▸ hz.1)
  have him : Complex.I ∈ (fun z : ℂ => z⁻¹) '' closedExteriorCore h := by
    refine ⟨Complex.I⁻¹, ⟨(coreClosure_inv_iff h Complex.I).mpr hi.1, ?_⟩, by simp⟩
    simp
  rw [core_eq_exterior_union_inverse (by omega)]
  exact hext.union ⟨Complex.I, hi, him⟩ (hext.image _ hinv)


/-- Complex conjugation preserves actual integer-polynomial roots. -/
theorem rootSet_conj_mem {h : ℤ} {z : ℂ} (hz : z ∈ rootSet h) :
    (starRingEnd ℂ) z ∈ rootSet h := by
  obtain ⟨p, hp, hb, hr⟩ := hz
  refine ⟨p, hp, hb, ?_⟩
  have hcomp : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := by
    ext n
    simp
  have he := p.hom_eval₂ (Int.castRingHom ℂ) (starRingEnd ℂ) z
  rw [hcomp, hr, map_zero] at he
  exact he.symm

/-- Conjugation preserves the actual non-real roots and hence their closure. -/
theorem core_conj_mem {h : ℤ} {z : ℂ} (hz : z ∈ coreClosure h) :
    (starRingEnd ℂ) z ∈ coreClosure h := by
  have himage : (starRingEnd ℂ) '' nonrealRootSet h ⊆ nonrealRootSet h := by
    rintro w ⟨v, hv, rfl⟩
    exact ⟨rootSet_conj_mem hv.1, by simpa using hv.2⟩
  exact closure_mono himage (mem_closure_image Complex.continuous_conj.continuousAt hz)

/-- The outward radial fold is the identity outside the unit disk. -/
def outwardFold (z : ℂ) : ℂ := if 1 ≤ ‖z‖ then z else ((starRingEnd ℂ) z)⁻¹

/-- The two formulas defining the fold agree on the unit circle. -/
theorem outward_fold_boundary {z : ℂ} (hz : ‖z‖ = 1) :
    z = ((starRingEnd ℂ) z)⁻¹ := by
  simp [Complex.inv_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq, hz]

/-- Pasting is checked on the actual frontier; inversion is used only away from zero. -/
theorem continuousOn_outwardFold {s : Set ℂ} (hs : (0 : ℂ) ∉ s) :
    ContinuousOn outwardFold s := by
  unfold outwardFold
  apply ContinuousOn.if
  · intro z hz
    have hn : 1 = ‖z‖ := frontier_le_subset_eq continuous_const continuous_norm hz.2
    exact outward_fold_boundary hn.symm
  · exact continuousOn_id
  · apply Complex.continuous_conj.continuousOn.inv₀
    intro z hz he
    have hz0 : z = 0 := by simpa using congrArg (starRingEnd ℂ) he
    exact hs (hz0 ▸ hz.1)

/-- The fold maps the actual core onto precisely its closed exterior. -/
theorem outwardFold_image_core {h : ℤ} (hh : 0 ≤ h) :
    outwardFold '' coreClosure h = closedExteriorCore h := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_cases hn : 1 ≤ ‖w‖
    · simpa [outwardFold, hn, closedExteriorCore] using And.intro hw hn
    · have hw0 : w ≠ 0 := fun he => zero_not_mem_core hh (he ▸ hw)
      have hc : ((starRingEnd ℂ) w)⁻¹ ∈ coreClosure h :=
        (coreClosure_inv_iff h _).mpr (core_conj_mem hw)
      refine ⟨by simpa [outwardFold, hn] using hc, ?_⟩
      change 1 ≤ ‖outwardFold w‖
      rw [outwardFold, if_neg hn, norm_inv, Complex.norm_conj,
        one_le_inv₀ (norm_pos_iff.mpr hw0)]
      exact (lt_of_not_ge hn).le
  · intro hz
    refine ⟨z, hz.1, ?_⟩
    exact if_pos (show 1 ≤ ‖z‖ from hz.2)

/-- Connectedness of the genuine whole-plane core is equivalent to that of its
closed exterior, with no local-connectedness assumption. -/
theorem core_connected_iff_closedExterior_connected {h : ℤ} (hh : 1 ≤ h) :
    IsConnected (coreClosure h) ↔ IsConnected (closedExteriorCore h) := by
  constructor
  · intro hc
    rw [← outwardFold_image_core (by omega : 0 ≤ h)]
    exact hc.image outwardFold (continuousOn_outwardFold (zero_not_mem_core (by omega)))
  · exact core_connected_of_closedExterior_connected hh

/-- An excluded boundary traps every connected component that meets its open region. -/
theorem component_subset_of_frontier_disjoint {s u : Set ℂ} (hu : IsOpen u)
    (hfront : Disjoint (frontier u) s) {x : ℂ} (hxs : x ∈ s) (hxu : x ∈ u) :
    connectedComponentIn s x ⊆ u := by
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hu
    ⟨x, mem_connectedComponentIn hxs, hxu⟩
  rintro z ⟨hzc, hzx⟩
  by_contra hzu
  have hzfront : z ∈ frontier u := by rw [hu.frontier_eq]; exact ⟨hzc, hzu⟩
  exact Set.disjoint_left.mp hfront hzfront (connectedComponentIn_subset s x hzx)

/-- Two witnesses on opposite sides of an excluded boundary belong to different components. -/
theorem components_ne_of_frontier_disjoint {s u : Set ℂ} (hu : IsOpen u)
    (hfront : Disjoint (frontier u) s) {x y : ℂ} (hxs : x ∈ s) (hxu : x ∈ u)
    (hys : y ∈ s) (hyu : y ∉ u) : connectedComponentIn s x ≠ connectedComponentIn s y := by
  intro heq
  have hyx : y ∈ connectedComponentIn s x := heq ▸ mem_connectedComponentIn hys
  exact hyu (component_subset_of_frontier_disjoint hu hfront hxs hxu hyx)

/-- An excluded open-region boundary and two genuine core witnesses force disconnection. -/
theorem not_connected_of_frontier_disjoint {s u : Set ℂ} (hu : IsOpen u)
    (hfront : Disjoint (frontier u) s) {x y : ℂ} (hxs : x ∈ s) (hxu : x ∈ u)
    (hys : y ∈ s) (hyu : y ∉ u) : ¬ IsConnected s := by
  intro hs
  apply components_ne_of_frontier_disjoint hu hfront hxs hxu hys hyu
  rw [hs.isPreconnected.connectedComponentIn hxs, hs.isPreconnected.connectedComponentIn hys]

/-- Any finite family of separated witnesses yields that many distinct actual components. -/
theorem component_map_injective_of_separators {n : ℕ} {s : Set ℂ}
    (u : Fin n → Set ℂ) (x : Fin n → ℂ)
    (hu : ∀ i, IsOpen (u i)) (hfront : ∀ i, Disjoint (frontier (u i)) s)
    (hxs : ∀ i, x i ∈ s) (hxu : ∀ i, x i ∈ u i)
    (hsep : ∀ i j, i ≠ j → x j ∉ u i) :
    Function.Injective (fun i => connectedComponentIn s (x i)) := by
  intro i j heq
  by_contra hij
  exact components_ne_of_frontier_disjoint (hu i) (hfront i) (hxs i) (hxu i)
    (hxs j) (hsep i j hij) heq


/-- Every natural height lies between consecutive pronic numbers. -/
theorem exists_pronic_interval (h : ℕ) :
    ∃ m : ℕ, m * (m + 1) ≤ h ∧ h < (m + 1) * (m + 2) := by
  let P : ℕ → Prop := fun m => m * (m + 1) ≤ h
  let m := Nat.findGreatest P h
  have hm : m * (m + 1) ≤ h := Nat.findGreatest_spec (P := P) (Nat.zero_le h) (by simp [P])
  refine ⟨m, hm, ?_⟩
  by_contra ht
  have hnext : P (m + 1) := by
    simpa [P, Nat.add_assoc] using le_of_not_gt ht
  have hmbound : m + 1 ≤ h := by dsimp [P] at hnext; nlinarith
  exact Nat.findGreatest_is_greatest (show Nat.findGreatest P h < m + 1 by omega) hmbound hnext

/-- Natural and integer conventions for the distinguished height family coincide. -/
theorem connectedHeight_nat_iff (h : ℕ) :
    ConnectedHeight (h : ℤ) ↔ ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1) := by
  constructor
  · rintro ⟨q, hq, heq⟩
    refine ⟨q, hq, ?_⟩
    have hcast : ((q * (q - 1) : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
    exact_mod_cast heq.trans hcast.symm
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]; norm_num

/-- A height outside the distinguished family lies strictly inside one pronic block. -/
theorem exists_pronic_gap {h : ℕ} (hh : 1 ≤ h) (hn : ¬ ConnectedHeight (h : ℤ)) :
    ∃ q : ℕ, 1 ≤ q ∧ q * (q - 1) < h ∧ h < q * (q + 1) := by
  obtain ⟨m, hlow, hupp⟩ := exists_pronic_interval h
  have hne : m * (m + 1) ≠ h := by
    intro heq
    apply hn
    apply (connectedHeight_nat_iff h).mpr
    have hm : 1 ≤ m := by
      by_contra hm
      have hm0 : m = 0 := by omega
      simp only [hm0, zero_mul] at heq
      omega
    refine ⟨m + 1, by omega, ?_⟩
    simpa [Nat.mul_comm] using heq.symm
  refine ⟨m + 1, by omega, ?_, ?_⟩
  · simpa [Nat.mul_comm] using lt_of_le_of_ne hlow hne
  · simpa [Nat.add_assoc] using hupp

/-- Distinct pronic blocks cannot overlap at an integer height. -/
theorem pronic_gap_unique {h q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hlq : q * (q - 1) < h) (huq : h < q * (q + 1))
    (hlr : r * (r - 1) < h) (hur : h < r * (r + 1)) : q = r := by
  have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have hrsub : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rcases lt_trichotomy q r with hqr | hqr | hrq
  · have hrel : q ≤ r - 1 := by omega
    have hprod := Nat.mul_le_mul hrel (by omega : q + 1 ≤ r)
    nlinarith
  · exact hqr
  · have hrel : r ≤ q - 1 := by omega
    have hprod := Nat.mul_le_mul hrel (by omega : r + 1 ≤ q)
    nlinarith

/-- The unbounded-height part of the manuscript uses exactly q ≥ 5. -/
theorem exists_unique_large_pronic_gap {h : ℕ} (hh : 20 ≤ h)
    (hn : ¬ ConnectedHeight (h : ℤ)) :
    ∃! q : ℕ, 5 ≤ q ∧ q * (q - 1) < h ∧ h < q * (q + 1) := by
  obtain ⟨q, hq, hlq, huq⟩ := exists_pronic_gap (by omega) hn
  have hq5 : 5 ≤ q := by
    by_contra hnot
    have hq4 : q ≤ 4 := by omega
    have hprod := Nat.mul_le_mul hq4 (by omega : q + 1 ≤ 5)
    omega
  refine ⟨q, ⟨hq5, hlq, huq⟩, ?_⟩
  rintro r ⟨hr, hlr, hur⟩
  exact pronic_gap_unique (by omega) hq hlr hur hlq huq

/-- The three separator ranges exhaust every large pronic gap, without sampling heights. -/
theorem separator_ranges_exhaust_gap {h q : ℤ}
    (hlow : q * (q - 1) < h) (hupp : h < q * (q + 1)) :
    (q * (q - 1) + 1 ≤ h ∧ h ≤ q ^ 2 - 3) ∨
    (q ^ 2 - 2 ≤ h ∧ h ≤ q ^ 2) ∨
    (q ^ 2 + 1 ≤ h ∧ h ≤ q * (q + 1) - 1) := by
  by_cases hfirst : h ≤ q ^ 2 - 3
  · exact Or.inl ⟨by omega, hfirst⟩
  · by_cases hsecond : h ≤ q ^ 2
    · exact Or.inr (Or.inl ⟨by omega, hsecond⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Nonemptiness of all three uniform separator ranges. -/
theorem separator_ranges_nonempty {q : ℤ} (hq : 5 ≤ q) :
    q * (q - 1) + 1 ≤ q ^ 2 - 3 ∧ q ^ 2 - 2 ≤ q ^ 2 ∧
    q ^ 2 + 1 ≤ q * (q + 1) - 1 := by
  constructor
  · nlinarith
  constructor <;> nlinarith


/-- Concrete geometric evidence of a separator in the actual global core. -/
def HasCoreSeparator (h : ℤ) : Prop :=
  ∃ u : Set ℂ, IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧
    ∃ x y : ℂ, x ∈ coreClosure h ∧ x ∈ u ∧ y ∈ coreClosure h ∧ y ∉ u

/-- The geometric separator interface implies genuine core disconnection. -/
theorem core_separator_not_connected {h : ℤ} (hs : HasCoreSeparator h) :
    ¬ IsConnected (coreClosure h) := by
  obtain ⟨u, hu, hf, x, y, hx, hxu, hy, hyu⟩ := hs
  exact not_connected_of_frontier_disjoint hu hf hx hxu hy hyu

/-- Unproved analytic inputs for the positive half. No instance of this structure
is supplied: its fields must still be obtained from the return-cover and
planar-regularity proofs on the actual root sets. -/
structure ConnectedExteriorInputs : Prop where
  height_two : IsConnected (closedExteriorCore 2)
  height_six : IsConnected (closedExteriorCore 6)
  higher : ∀ q : ℕ, 4 ≤ q → IsConnected (closedExteriorCore ((q : ℤ) * ((q : ℤ) - 1)))

/-- Unproved actual-set realization of the finite and uniform separator families.
The integer domains match the manuscript's three exhaustive height ranges.
No instance of this structure is supplied by abstract checker-soundness lemmas. -/
structure SeparatorCoverage : Prop where
  small : ∀ h : ℕ, 1 ≤ h → h < 20 → ¬ ConnectedHeight (h : ℤ) → HasCoreSeparator (h : ℤ)
  vertical : ∀ h q : ℤ, 5 ≤ q → q * (q - 1) + 1 ≤ h → h ≤ q ^ 2 - 3 → HasCoreSeparator h
  bounded : ∀ h q : ℤ, 5 ≤ q → q ^ 2 - 2 ≤ h → h ≤ q ^ 2 → HasCoreSeparator h
  proper : ∀ h q : ℤ, 5 ≤ q → q ^ 2 + 1 ≤ h → h ≤ q * (q + 1) - 1 → HasCoreSeparator h

/-- Arithmetic exhaustion assembles actual separators if every stated family
has been realized. This remains conditional on `SeparatorCoverage`. -/
theorem separator_coverage_all (cover : SeparatorCoverage) {h : ℕ} (hh : 1 ≤ h)
    (hn : ¬ ConnectedHeight (h : ℤ)) : HasCoreSeparator (h : ℤ) := by
  by_cases hsmall : h < 20
  · exact cover.small h hh hsmall hn
  · obtain ⟨q, ⟨hq, hl, hu⟩, _⟩ := exists_unique_large_pronic_gap (by omega) hn
    have hqz : (5 : ℤ) ≤ q := by exact_mod_cast hq
    have hlz : (q : ℤ) * ((q : ℤ) - 1) < (h : ℤ) := by
      have hcast : ((q * (q - 1) : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
      rw [← hcast]
      exact_mod_cast hl
    have huz : (h : ℤ) < (q : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hu
    rcases separator_ranges_exhaust_gap hlz huz with hr | hr | hr
    · exact cover.vertical h q hqz hr.1 hr.2
    · exact cover.bounded h q hqz hr.1 hr.2
    · exact cover.proper h q hqz hr.1 hr.2

/-- CONDITIONAL assembly of the exact main classification. Both proof-bearing
input structures remain uninstantiated; this theorem is not a formalization
of the main theorem by itself and must not satisfy the submission gate. -/
theorem conditional_classification_assembly (positive : ConnectedExteriorInputs)
    (negative : SeparatorCoverage) :
    ∀ h : ℕ, 1 ≤ h → (IsConnected (coreClosure (h : ℤ)) ↔
      ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)) := by
  intro h hh
  rw [← connectedHeight_nat_iff h]
  constructor
  · intro hc
    by_contra hn
    exact core_separator_not_connected (separator_coverage_all negative hh hn) hc
  · rintro ⟨q, hq, heq⟩
    apply core_connected_of_closedExterior_connected (by exact_mod_cast hh)
    rw [heq]
    by_cases hq2 : q = 2
    · subst q
      norm_num
      exact positive.height_two
    by_cases hq3 : q = 3
    · subst q
      norm_num
      exact positive.height_six
    exact positive.higher q (by omega)

end ArithmeticTopology.Classification

#print axioms ArithmeticTopology.Classification.root_norm_lt_height_add_one
#print axioms ArithmeticTopology.Classification.root_norm_lower
#print axioms ArithmeticTopology.Classification.core_norm_bounds
#print axioms ArithmeticTopology.Classification.zero_not_mem_core
#print axioms ArithmeticTopology.Classification.I_mem_core
#print axioms ArithmeticTopology.Classification.core_eq_exterior_union_inverse
#print axioms ArithmeticTopology.Classification.core_connected_of_closedExterior_connected
#print axioms ArithmeticTopology.Classification.rootSet_conj_mem
#print axioms ArithmeticTopology.Classification.core_conj_mem
#print axioms ArithmeticTopology.Classification.outward_fold_boundary
#print axioms ArithmeticTopology.Classification.continuousOn_outwardFold
#print axioms ArithmeticTopology.Classification.outwardFold_image_core
#print axioms ArithmeticTopology.Classification.core_connected_iff_closedExterior_connected
#print axioms ArithmeticTopology.Classification.component_subset_of_frontier_disjoint
#print axioms ArithmeticTopology.Classification.components_ne_of_frontier_disjoint
#print axioms ArithmeticTopology.Classification.not_connected_of_frontier_disjoint
#print axioms ArithmeticTopology.Classification.component_map_injective_of_separators
#print axioms ArithmeticTopology.Classification.exists_pronic_interval
#print axioms ArithmeticTopology.Classification.connectedHeight_nat_iff
#print axioms ArithmeticTopology.Classification.exists_pronic_gap
#print axioms ArithmeticTopology.Classification.pronic_gap_unique
#print axioms ArithmeticTopology.Classification.exists_unique_large_pronic_gap
#print axioms ArithmeticTopology.Classification.separator_ranges_exhaust_gap
#print axioms ArithmeticTopology.Classification.separator_ranges_nonempty
#print axioms ArithmeticTopology.Classification.core_separator_not_connected
#print axioms ArithmeticTopology.Classification.separator_coverage_all
#print axioms ArithmeticTopology.Classification.conditional_classification_assembly
