import Pronic.SquareHeights
import Pronic.RationalAnchors

/-!
# From the separation of components to Theorems B and C

For the core `𝒞_h` as defined in `Pronic/Statements.lean`:

* `infinitely_many_components`: for every `h ≥ 5` that is not pronic, `𝒞_h` has infinitely many
  connected components;
* `theoremB_components`, `theoremC_components`: Theorems B and C of the paper without the clauses on
  planar interior and (for B) on the component of the unit circle.

The files up to this one do not use the interior of the core. With `DenseInterior`, the density of the
interior (Proposition 2.4 of the paper), and the connectedness of the pronic cores they give the
remaining clauses:

* `theoremC_of`: `DenseInterior → TheoremC`;
* `theoremB_interior`: Theorem B without its last clause, from `DenseInterior`;
* `theoremB_of_connected`: Theorem B, from `DenseInterior` and the connected pronic cores;
* `theoremB_of`, `corollaryDichotomy_of`: Theorem B and Corollary 1.1, from `TheoremA` and
  `DenseInterior`.

`Pronic/MainResults.lean` proves `DenseInterior` and collects the main results.
-/

open Filter Topology Set Polynomial

namespace Pronic.Cascade

noncomputable section

/-! ### Symmetries of the core -/

theorem R_neg {h : ℕ} {z : ℂ} (hz : z ∈ Spec.R h) : -z ∈ Spec.R h := by
  obtain ⟨p, hp0, hpH, hpz⟩ := hz
  refine ⟨p.comp (C (-1) * X), ?_, fun k => ?_, ?_⟩
  · intro h0
    apply hp0
    ext k
    have := congrArg (fun q : ℤ[X] => q.coeff k) h0
    simp only [comp_C_mul_X_coeff, coeff_zero] at this ⊢
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (pow_ne_zero _ (by norm_num))
  · rw [comp_C_mul_X_coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact hpH k
  · rw [eval₂_comp]
    simpa using hpz

theorem R_inv {h : ℕ} {z : ℂ} (hz : z ∈ Spec.R h) (h0 : z ≠ 0) : z⁻¹ ∈ Spec.R h := by
  obtain ⟨p, hp0, hpH, hpz⟩ := hz
  refine ⟨p.reverse, fun h1 => hp0 (reverse_eq_zero.1 h1), fun k => ?_, ?_⟩
  · rw [coeff_reverse]; exact hpH _
  · let _ := invertibleOfNonzero h0
    have := (eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z p).2 hpz
    rwa [invOf_eq_inv] at this

theorem C_neg {h : ℕ} {z : ℂ} (hz : z ∈ Spec.C h) : -z ∈ Spec.C h := by
  refine map_mem_closure continuous_neg hz ?_
  rintro w ⟨h1, h2⟩
  exact ⟨R_neg h1, by simpa using h2⟩

theorem C_inv {h : ℕ} {z : ℂ} (hz : z ∈ Spec.C h) (h0 : z ≠ 0) : z⁻¹ ∈ Spec.C h := by
  have h1 : Tendsto (fun w : ℂ => w⁻¹) (𝓝[{w | w ∈ Spec.R h ∧ w.im ≠ 0}] z) (𝓝 z⁻¹) :=
    (continuousAt_inv₀ h0).continuousWithinAt
  have : (𝓝[{w | w ∈ Spec.R h ∧ w.im ≠ 0}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  refine ⟨R_inv hw.1 hw0, ?_⟩
  rw [Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.2 hw.2) (Complex.normSq_pos.2 hw0).ne'

theorem C_mono {h h' : ℕ} (hh : h ≤ h') : Spec.C h ⊆ Spec.C h' := by
  refine closure_mono ?_
  rintro z ⟨⟨p, h1, h2, h3⟩, h4⟩
  exact ⟨⟨p, h1, fun k => (h2 k).trans (by exact_mod_cast hh), h3⟩, h4⟩

/-- Clopen parts are carried along by negation. -/
theorem parts_neg {S K L : Set ℂ} {w : ℂ} {ε : ℝ} (hS : ∀ z ∈ S, -z ∈ S) (hK : IsClosed K)
    (hL : IsClosed L) (hd : Disjoint K L) (hc : S ⊆ K ∪ L) (hb : K ⊆ Metric.ball w ε) :
    ∃ K' L' : Set ℂ, IsClosed K' ∧ IsClosed L' ∧ Disjoint K' L' ∧ S ⊆ K' ∪ L' ∧
      K' ⊆ Metric.ball (-w) ε ∧ ∀ z ∈ K, -z ∈ K' := by
  refine ⟨(fun z => -z) ⁻¹' K, (fun z => -z) ⁻¹' L, hK.preimage continuous_neg,
    hL.preimage continuous_neg, hd.preimage _, fun z hz => hc (hS z hz), fun z hz => ?_, fun z hz => ?_⟩
  · have := hb hz
    rw [Metric.mem_ball] at this ⊢
    rwa [← dist_neg_neg, neg_neg]
  · show - -z ∈ K
    rwa [neg_neg]

/-- Small clopen parts are carried along by inversion. -/
theorem parts_inv {S : Set ℂ} {w : ℂ} (hw : w ≠ 0) (hS : ∀ z ∈ S, z ≠ 0 → z⁻¹ ∈ S) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ K L : Set ℂ, IsClosed K → IsClosed L → Disjoint K L → S ⊆ K ∪ L →
      K ⊆ Metric.ball w δ → ∃ K' L' : Set ℂ, IsClosed K' ∧ IsClosed L' ∧ Disjoint K' L' ∧ S ⊆ K' ∪ L' ∧
        K' ⊆ Metric.ball w⁻¹ ε ∧ ∀ z ∈ K, z⁻¹ ∈ K' := by
  have hev : ∀ᶠ z in 𝓝 w, z ≠ 0 ∧ z⁻¹ ∈ Metric.ball w⁻¹ ε :=
    (eventually_ne_nhds hw).and ((continuousAt_inv₀ hw).eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨δ, hδ, fun K L hK hL hd hc hb => ?_⟩
  have hK0 : ∀ z ∈ K, z ≠ 0 := fun z hz => (hδ' z (hb hz)).1
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK (Metric.isBounded_ball.subset hb)
  have hcont : ContinuousOn (fun z : ℂ => z⁻¹) K := fun z hz =>
    (continuousAt_inv₀ (hK0 z hz)).continuousWithinAt
  refine ⟨(fun z => z⁻¹) '' K, {z | z = 0 ∨ z⁻¹ ∈ L}, (hKc.image_of_continuousOn hcont).isClosed, ?_,
    ?_, fun z hz => ?_, ?_, fun z hz => ⟨z, hz, rfl⟩⟩
  · have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ (fun z : ℂ => z⁻¹) ⁻¹' Lᶜ) :=
      ContinuousOn.isOpen_inter_preimage (fun z hz => (continuousAt_inv₀ hz).continuousWithinAt)
        isOpen_ne hL.isOpen_compl
    have e : {z : ℂ | z = 0 ∨ z⁻¹ ∈ L} = ({z : ℂ | z ≠ 0} ∩ (fun z : ℂ => z⁻¹) ⁻¹' Lᶜ)ᶜ := by
      ext z
      by_cases hz : z = 0 <;> simp [hz]
    rw [e]
    exact hopen.isClosed_compl
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (h1 | h1)
    · exact hK0 z hz (inv_eq_zero.1 h1)
    · simp only [inv_inv] at h1
      exact Set.disjoint_left.1 hd hz h1
  · by_cases h0 : z = 0
    · exact Or.inr (Or.inl h0)
    · rcases hc (hS z hz h0) with h1 | h1
      · exact Or.inl ⟨z⁻¹, h1, inv_inv z⟩
      · exact Or.inr (Or.inr h1)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hδ' z (hb hz)).2

variable {H : ℕ} {w : ℂ}

theorem SmallParts.neg (h : SmallParts H w) : SmallParts H (-w) := fun ε hε => by
  obtain ⟨K, L, h1, h2, h3, h4, h5, z, h6, h7⟩ := h ε hε
  obtain ⟨K', L', k1, k2, k3, k4, k5, k6⟩ := parts_neg (fun z hz => C_neg hz) h1 h2 h3 h4 h5
  exact ⟨K', L', k1, k2, k3, k4, k5, -z, k6 z h6, C_neg h7⟩

theorem SmallPartsAt.neg (h : SmallPartsAt H w) : SmallPartsAt H (-w) := fun ε hε => by
  obtain ⟨K, L, h1, h2, h3, h4, h5, h6, h7⟩ := h ε hε
  obtain ⟨K', L', k1, k2, k3, k4, k5, k6⟩ := parts_neg (fun z hz => C_neg hz) h1 h2 h3 h4 h5
  exact ⟨K', L', k1, k2, k3, k4, k5, k6 w h6, C_neg h7⟩

theorem SmallParts.inv (h : SmallParts H w) (hw : w ≠ 0) : SmallParts H w⁻¹ := fun ε hε => by
  obtain ⟨δ, hδ, hδ'⟩ := parts_inv hw (fun z hz h0 => C_inv (h := H) hz h0) hε
  obtain ⟨K, L, h1, h2, h3, h4, h5, z, h6, h7⟩ := h (min δ ‖w‖) (lt_min hδ (norm_pos_iff.2 hw))
  obtain ⟨K', L', k1, k2, k3, k4, k5, k6⟩ := hδ' K L h1 h2 h3 h4
    (h5.trans (Metric.ball_subset_ball (min_le_left _ _)))
  have hz0 : z ≠ 0 := by
    rintro rfl
    have := h5 h6
    rw [Metric.mem_ball, dist_zero_left] at this
    exact lt_irrefl _ (this.trans_le (min_le_right _ _))
  exact ⟨K', L', k1, k2, k3, k4, k5, z⁻¹, k6 z h6, C_inv h7 hz0⟩

theorem SmallPartsAt.inv (h : SmallPartsAt H w) (hw : w ≠ 0) : SmallPartsAt H w⁻¹ := fun ε hε => by
  obtain ⟨δ, hδ, hδ'⟩ := parts_inv hw (fun z hz h0 => C_inv (h := H) hz h0) hε
  obtain ⟨K, L, h1, h2, h3, h4, h5, h6, h7⟩ := h δ hδ
  obtain ⟨K', L', k1, k2, k3, k4, k5, k6⟩ := hδ' K L h1 h2 h3 h4 h5
  exact ⟨K', L', k1, k2, k3, k4, k5, k6 w h6, C_inv h7 hw⟩

/-- The four points `±w, ±1/w` behave alike. -/
theorem SmallParts.four (h : SmallParts H w) (hw : w ≠ 0) : ∀ v ∈ Spec.fourPoints w, SmallParts H v := by
  intro v hv
  simp only [Spec.fourPoints, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact h
  · exact h.neg
  · exact h.inv hw
  · exact (h.inv hw).neg

theorem SmallPartsAt.four (h : SmallPartsAt H w) (hw : w ≠ 0) :
    ∀ v ∈ Spec.fourPoints w, SmallPartsAt H v := by
  intro v hv
  simp only [Spec.fourPoints, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact h
  · exact h.neg
  · exact h.inv hw
  · exact (h.inv hw).neg

theorem fourPoints_inv (w : ℂ) : Spec.fourPoints w⁻¹ = Spec.fourPoints w := by
  ext v
  simp only [Spec.fourPoints, mem_insert_iff, mem_singleton_iff, inv_inv]
  tauto

/-- All points of `fourPoints t` are real if `t` is. -/
theorem fourPoints_real {t : ℝ} {v : ℂ} (hv : v ∈ Spec.fourPoints t) : ∃ s : ℝ, v = s := by
  simp only [Spec.fourPoints, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨t, rfl⟩
  · exact ⟨-t, by push_cast; rfl⟩
  · exact ⟨t⁻¹, by push_cast; rfl⟩
  · exact ⟨-t⁻¹, by push_cast; rfl⟩

/-! ### Unconditional results -/

theorem rational_parts {p h : ℕ} (hp : 3 ≤ p) (h1 : (p - 1) ^ 2 + 1 ≤ h) (h2 : h ≤ p ^ 2 - 3)
    (h3 : h ≠ p * (p - 1)) :
    (∀ w ∈ Spec.fourPoints (p : ℂ), SmallParts h w) ∧
      (h < p * (p - 1) → ∀ w ∈ Spec.fourPoints (p : ℂ), SmallPartsAt h w) := by
  have e : ((1 / (p : ℝ) : ℝ) : ℂ) = (p : ℂ)⁻¹ := by push_cast; rw [one_div]
  have hp0 : (p : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : p ≠ 0))
  obtain ⟨k1', k2⟩ := rational_anchor hp h1 h2 h3
  have k1 := k1'.smallParts
  rw [e] at k1 k2
  rw [← fourPoints_inv]
  exact ⟨k1.four hp0, fun h4 => (k2 h4).four hp0⟩

/-- **Theorem B**, without the clauses on planar interior and on the component of the unit circle. -/
theorem theoremB_components {p h : ℕ} (hp : 3 ≤ p) (h1 : (p - 1) ^ 2 + 1 ≤ h) (h2 : h ≤ p ^ 2 - 3)
    (h3 : h ≠ p * (p - 1)) :
    Spec.InfinitelyManyComponents (Spec.C h) ∧
      (∀ w ∈ Spec.fourPoints (p : ℂ),
        ComponentsAccumulate (Spec.C h) w ∧ ¬ Spec.LocallyConnectedAt (Spec.C h) w) ∧
      (h < p * (p - 1) → ∀ w ∈ Spec.fourPoints (p : ℂ), connectedComponentIn (Spec.C h) w = {w}) := by
  obtain ⟨k1, k2⟩ := rational_parts hp h1 h2 h3
  have k3 : ∀ w ∈ Spec.fourPoints (p : ℂ),
      ComponentsAccumulate (Spec.C h) w ∧ ¬ Spec.LocallyConnectedAt (Spec.C h) w := fun w hw => by
    have hw' : w ∈ Spec.fourPoints ((p : ℝ) : ℂ) := by simpa using hw
    obtain ⟨s, rfl⟩ := fourPoints_real hw'
    exact (k1 _ hw).accumulate
  exact ⟨(k3 p (by simp [Spec.fourPoints])).1.infinite, k3, fun h4 w hw => singleton_of_small (k2 h4 w hw)⟩

/-- **Theorem C**, without the clause on planar interior. -/
theorem theoremC_components (q k : ℕ) (hq : 3 ≤ q) (hk : k ≤ 2) :
    ∃ t : ℝ, 1 / ((q : ℝ) + 1) < t ∧ t < 1 / (q : ℝ) ∧ ∀ w ∈ Spec.fourPoints (t : ℂ),
      ComponentsAccumulate (Spec.C (q ^ 2 - 2 + k)) w ∧
        ¬ Spec.LocallyConnectedAt (Spec.C (q ^ 2 - 2 + k)) w := by
  obtain ⟨t, h1, h2, h3'⟩ := square_anchor q k hq hk
  have h3 := h3'.smallParts
  have ht : 0 < t := lt_trans (by positivity) h1
  refine ⟨t, h1, h2, fun w hw => ?_⟩
  have := h3.four (by exact_mod_cast ht.ne') w hw
  obtain ⟨s, rfl⟩ := fourPoints_real hw
  exact this.accumulate

/-- A height `h ≥ 5` lies in the range of Theorem B, is pronic, or is next to a square. -/
theorem height_cases (h : ℕ) (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) :
    (∃ p, 3 ≤ p ∧ (p - 1) ^ 2 + 1 ≤ h ∧ h ≤ p ^ 2 - 3 ∧ h ≠ p * (p - 1)) ∨
      ∃ q k, 3 ≤ q ∧ k ≤ 2 ∧ h = q ^ 2 - 2 + k := by
  classical
  -- `p` is the least natural number with `h ≤ p²`
  have hex : ∃ p : ℕ, h ≤ p ^ 2 := ⟨h, by nlinarith⟩
  obtain ⟨p, hp1, hp2⟩ : ∃ p : ℕ, h ≤ p ^ 2 ∧ (p - 1) ^ 2 < h := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hpos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · have := Nat.find_spec hex
        rw [h0] at this
        omega
      · exact h0
    exact Nat.find_min hex (Nat.sub_lt hpos one_pos) hcon
  have hp3 : 3 ≤ p := by
    by_contra hlt
    have h1 : p ≤ 2 := by omega
    have : p ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have hsq : 9 ≤ p ^ 2 := by nlinarith
  rcases le_or_gt h (p ^ 2 - 3) with hle | hgt
  · exact Or.inl ⟨p, hp3, by omega, hle, fun he => hp ⟨p, by omega, he⟩⟩
  · exact Or.inr ⟨p, h - (p ^ 2 - 2), hp3, by omega, by omega⟩

/-- **Infinitely many components.** At every height `h ≥ 5` that is not pronic, the closure of the
nonreal roots of integer polynomials of height at most `h` has infinitely many connected
components. -/
theorem infinitely_many_components (h : ℕ) (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) :
    Spec.InfinitelyManyComponents (Spec.C h) := by
  rcases height_cases h h5 hp with ⟨p, h1, h2, h3, h4⟩ | ⟨q, k, h1, h2, rfl⟩
  · exact (theoremB_components h1 h2 h3 h4).1
  · obtain ⟨t, -, -, ht⟩ := theoremC_components q k h1 h2
    exact (ht t (by simp [Spec.fourPoints])).1.infinite

/-! ### Results that use Theorem A or the density of the interior -/

/-- The interior of the core is dense in it (Proposition 2.4 of the paper). It is a hypothesis in this file;
`Pronic.denseInterior` proves it. -/
def DenseInterior : Prop := ∀ h : ℕ, 1 ≤ h → Spec.C h ⊆ closure (interior (Spec.C h))

theorem SmallParts.interior_accumulate (hD : DenseInterior) (hH : 1 ≤ H) {s : ℝ} (h : SmallParts H s) :
    Spec.InteriorComponentsAccumulate (Spec.C H) s := by
  set T : Set ℂ := interior (Spec.C H) ∩ {z | z.im ≠ 0} with hT
  have hdense : Dense {z : ℂ | z.im ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im
  have hTo : IsOpen T := isOpen_interior.inter (isOpen_ne.preimage Complex.continuous_im)
  have e : Spec.C H = closure T := by
    refine Subset.antisymm ((hD H hH).trans ?_) ?_
    · exact closure_minimal (hdense.open_subset_closure_inter isOpen_interior) isClosed_closure
    · exact closure_minimal (inter_subset_left.trans interior_subset) isClosed_closure
  rw [e]
  refine interior_accumulate_of_small (fun hs => hs.2 (Complex.ofReal_im s)) hTo ?_
  rw [← e]
  exact h

theorem theoremC_of (hD : DenseInterior) : Spec.TheoremC := by
  intro q hq k hk
  obtain ⟨t, h1, h2, h3'⟩ := square_anchor q k hq (by omega)
  have h3 := h3'.smallParts
  have ht : 0 < t := lt_trans (by positivity) h1
  have hH : 1 ≤ q ^ 2 - 2 + k := by
    have : 9 ≤ q ^ 2 := by nlinarith
    omega
  refine ⟨t, h1, h2, fun w hw => ?_⟩
  have := h3.four (by exact_mod_cast ht.ne') w hw
  obtain ⟨s, rfl⟩ := fourPoints_real hw
  exact ⟨this.interior_accumulate hD hH, this.accumulate.2⟩

theorem exp_natCast_mul' (n : ℕ) (x : ℂ) : Complex.exp (n * x) = Complex.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← ih, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The point `1` belongs to every core: it is a limit of nonreal roots of unity. -/
theorem one_mem_C {h : ℕ} (hh : 1 ≤ h) : (1 : ℂ) ∈ Spec.C h := by
  have h1 : Tendsto (fun n : ℕ => Complex.exp (2 * Real.pi * Complex.I / ((n + 3 : ℕ) : ℂ))) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 2 * Real.pi * Complex.I / ((n + 3 : ℕ) : ℂ)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi))).mul_const Complex.I
      refine (h3.comp (tendsto_add_atTop_nat 3)).congr fun n => ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    have := (Complex.continuous_exp.tendsto 0).comp h2
    rwa [Complex.exp_zero] at this
  refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ⟨?_, ?_⟩)
  · refine ⟨X ^ (n + 3) - 1, ?_, fun k => ?_, ?_⟩
    · exact (monic_X_pow_sub_C (1 : ℤ) (by omega : n + 3 ≠ 0)).ne_zero
    · rw [coeff_sub, coeff_X_pow, coeff_one]
      have : (1 : ℤ) ≤ h := by exact_mod_cast hh
      split_ifs <;> simp <;> omega
    · rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← exp_natCast_mul',
        mul_div_cancel₀ _ (by exact_mod_cast (by omega : n + 3 ≠ 0)), Complex.exp_two_pi_mul_I, sub_self]
  · have e : 2 * Real.pi * Complex.I / ((n + 3 : ℕ) : ℂ) = ((2 * Real.pi / ((n + 3 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.exp_ofReal_mul_I_im]
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Real.pi_pos]

/-- **Theorem B** without its last clause, from the density of the interior. -/
theorem theoremB_interior (hD : DenseInterior) {p h : ℕ} (hp : 3 ≤ p) (h1 : (p - 1) ^ 2 + 1 ≤ h)
    (h2 : h ≤ p ^ 2 - 3) (h3 : h ≠ p * (p - 1)) :
    Spec.InfinitelyManyComponents (Spec.C h) ∧
      (∀ w ∈ Spec.fourPoints (p : ℂ),
        Spec.InteriorComponentsAccumulate (Spec.C h) w ∧ ¬ Spec.LocallyConnectedAt (Spec.C h) w) ∧
      (h < p * (p - 1) → ∀ w ∈ Spec.fourPoints (p : ℂ), connectedComponentIn (Spec.C h) w = {w}) := by
  obtain ⟨k1, k2, k3⟩ := theoremB_components hp h1 h2 h3
  refine ⟨k1, fun w hw => ⟨?_, (k2 w hw).2⟩, k3⟩
  have hw' : w ∈ Spec.fourPoints ((p : ℝ) : ℂ) := by simpa using hw
  obtain ⟨s, rfl⟩ := fourPoints_real hw'
  exact ((rational_parts hp h1 h2 h3).1 _ hw).interior_accumulate hD (by omega)

/-- **Theorem B**, from the connectedness of the cores at the pronic heights `h ≥ 6` and the density of
the interior. -/
theorem theoremB_of_connected (hP : ∀ q : ℕ, 3 ≤ q → IsConnected (Spec.C (q * (q - 1))))
    (hD : DenseInterior) : Spec.TheoremB := by
  intro p h hp h1 h2 h3
  obtain ⟨k1, k2, k3⟩ := theoremB_interior hD hp h1 h2 h3
  refine ⟨k1, k2, k3, fun h4 w hw => ?_⟩
  -- the pronic core below is connected and contains `1` and the four points
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have hconn := hP (r + 1) hp
  rw [Nat.add_sub_cancel] at h1 h4 hconn
  have hr : 2 ≤ r := by omega
  have hlt : r ^ 2 + 1 < (r + 1) * r := by nlinarith
  have hle : r ^ 2 + 1 ≤ (r + 1) ^ 2 - 3 := by
    have : r ^ 2 + 4 ≤ (r + 1) ^ 2 := by nlinarith
    omega
  have hwC : w ∈ Spec.C ((r + 1) * r) := by
    have h5 := (rational_parts (p := r + 1) (h := r ^ 2 + 1) hp (by rw [Nat.add_sub_cancel]) hle
      (by rw [Nat.add_sub_cancel]; omega)).2 (by rw [Nat.add_sub_cancel]; exact hlt) w hw
    obtain ⟨-, -, -, -, -, -, -, -, h6⟩ := h5 1 one_pos
    exact C_mono hlt.le h6
  exact hconn.isPreconnected.subset_connectedComponentIn (one_mem_C (by nlinarith)) (C_mono h4.le) hwC

theorem theoremB_of (hA : Spec.TheoremA) (hD : DenseInterior) : Spec.TheoremB := by
  refine theoremB_of_connected (fun q hq => ?_) hD
  have h1 : 1 ≤ q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  exact (hA _ h1).1.2 ⟨q, by omega, rfl⟩

/-- **Corollary 1.1** (dichotomy), from Theorem A and the density of the interior. -/
theorem corollaryDichotomy_of (hA : Spec.TheoremA) (hD : DenseInterior) : Spec.CorollaryDichotomy :=
  Spec.corollaryDichotomy_of_theorems hA (theoremB_of hA hD) (theoremC_of hD)

end

end Pronic.Cascade
