import ArithmeticTopology.PrefixAddresses
import ArithmeticTopology.ChainThickening

/-!
# Primitive crossing carriers force actual attractor connectedness

Actual prefix cylinders lie in their stated first pieces. Their scaled
separation contradicts intersection of paths in carrier neighborhoods whenever
the adjacent gap is positive. Carrier existence is kept explicit; connectedness
of the attractor and interiority are conclusions, not geometric premises.
-/
noncomputable section
open Set Metric Filter Finset
open scoped Topology
namespace ArithmeticTopology.CylinderCarriers
open ActualAttractor PrefixAddresses

private theorem prefixValue_succ_head (h : ℕ) (a : Address h) (m : ℕ) (z : ℂ) :
    prefixValue h a (m+1) z = (digit h (a 0) : ℂ) +
      z * prefixValue h (fun k => a (k+1)) m z := by
  unfold prefixValue
  rw [sum_range_succ']
  simp only [pow_zero, mul_one, mul_sum]
  have he : (∑ k ∈ range m, (digit h (a (k+1)) : ℂ) * z^(k+1)) =
      ∑ k ∈ range m, z * ((digit h (a (k+1)) : ℂ) * z^k) := by
    apply sum_congr rfl
    intro k hk
    rw [pow_succ]
    ring
  rw [he]
  ring

/-- Every finite prefix followed by any actual attractor point is again an
actual attractor point; no hypothetical self-cover data are used. -/
theorem prefix_cylinder_mem_attractor {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (a : Address h) (m : ℕ) {x : ℂ} (hx : x ∈ attractor h z) :
    prefixValue h a m z + z^m*x ∈ attractor h z := by
  induction m generalizing a with
  | zero => simpa [prefixValue] using hx
  | succ m ih =>
    have hp := piece_mem_attractor hz (a 0) (ih (fun k => a (k+1)))
    rw [prefixValue_succ_head]
    convert hp using 1
    simp only [piece, pow_succ]
    ring

private theorem prefix_cylinder_in_first_piece {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (a : Address h) (N : ℕ) {x : ℂ} (hx : x ∈ attractor h z) :
    ∃ y ∈ attractor h z,
      prefixValue h a (N+1) z + z^(N+1)*x = piece h z (a 0) y := by
  refine ⟨prefixValue h (fun k => a (k+1)) N z + z^N*x,
    prefix_cylinder_mem_attractor hz _ _ hx, ?_⟩
  rw [prefixValue_succ_head]
  simp only [piece, pow_succ]
  ring

/-- Consecutive first pieces give the exact lower bound on separation after
scaling two genuine equal-length cylinders. -/
theorem actual_cylinder_separation {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) (a b : Address h)
    (ha : a 0 = 0) (hb : b 0 = ⟨1, by omega⟩) (N : ℕ) {δ : ℝ}
    (hgap : ∀ x ∈ attractor h c⁻¹, ∀ y ∈ attractor h c⁻¹,
      δ ≤ dist (piece h c⁻¹ 0 x) (piece h c⁻¹ ⟨1, by omega⟩ y))
    {x y : ℂ} (hx : x ∈ attractor h c⁻¹) (hy : y ∈ attractor h c⁻¹) :
    ‖c‖^(N+1)*δ ≤ dist x (y + addressTranslation h a b (N+1) c) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hc))
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  obtain ⟨u, hu, heu⟩ := prefix_cylinder_in_first_piece hz a N hy
  obtain ⟨v, hv, hev⟩ := prefix_cylinder_in_first_piece hz b N hx
  rw [ha] at heu
  rw [hb] at hev
  have hd := hgap u hu v hv
  rw [← heu, ← hev] at hd
  have he : c^(N+1) *
      ((prefixValue h a (N+1) c⁻¹ + c⁻¹^(N+1)*y) -
        (prefixValue h b (N+1) c⁻¹ + c⁻¹^(N+1)*x)) =
      -(x - (y + addressTranslation h a b (N+1) c)) := by
    have hcancel : c^(N+1)*c⁻¹^(N+1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hc0, one_pow]
    unfold addressTranslation
    calc
      _ = c^(N+1)*(prefixValue h a (N+1) c⁻¹ - prefixValue h b (N+1) c⁻¹) +
          (c^(N+1)*c⁻¹^(N+1))*(y-x) := by ring
      _ = _ := by rw [hcancel]; ring
  have hscale := mul_le_mul_of_nonneg_left hd (pow_nonneg (norm_nonneg c) (N+1))
  have hn := congrArg norm he
  rw [norm_mul, norm_pow, norm_neg, ← dist_eq_norm, ← dist_eq_norm] at hn
  rwa [hn] at hscale

/-- A primitive path-crossing condition for two copies of a carrier. Paths
from the two anchor pairs, translated by w in the second copy, must meet. -/
def CrossingCarrier (D : Set ℂ) (a₀ a₁ b₀ b₁ w : ℂ) : Prop :=
  ∀ p : Path a₀ a₁, ∀ q : Path b₀ b₁,
    (∀ t, p t ∈ D) → (∀ t, q t ∈ D) → ∃ s t, p s = q t + w

/-- Primitive carrier crossing forces actual IFS connectedness whenever its
translation is supplied by two cylinders in consecutive first pieces. The only
small-gap premise is an explicit close pair in those actual first pieces. -/
theorem connected_of_cylinder_crossing {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) (a b : Address h)
    (ha : a 0 = 0) (hb : b 0 = ⟨1, by omega⟩) (N : ℕ)
    {D : Set ℂ} {ε : ℝ}
    (hD : thickening (ε/2) (attractor h c⁻¹) ⊆ D)
    {a₀ a₁ b₀ b₁ : ℂ}
    (ha₀ : a₀ ∈ attractor h c⁻¹) (ha₁ : a₁ ∈ attractor h c⁻¹)
    (hb₀ : b₀ ∈ attractor h c⁻¹) (hb₁ : b₁ ∈ attractor h c⁻¹)
    (hnear : ∃ u ∈ attractor h c⁻¹, ∃ v ∈ attractor h c⁻¹,
      dist (piece h c⁻¹ 0 u) (piece h c⁻¹ ⟨1, by omega⟩ v) < ε)
    (hcross : CrossingCarrier D a₀ a₁ b₀ b₁
      (addressTranslation h a b (N+1) c)) :
    IsConnected (attractor h c⁻¹) := by
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  obtain ⟨δ, hδ, hattain, hmin, hthick⟩ :=
    ChainThickening.actual_attractor_gap_thickening hh hz
  have hδε : δ < ε := by
    obtain ⟨u, hu, v, hv, huv⟩ := hnear
    exact lt_of_le_of_lt (hmin u hu v hv) huv
  have hδzero : δ = 0 := by
    by_contra hne
    have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hne)
    have hscale : 1 < ‖c‖^(N+1) := one_lt_pow₀ hc (by omega)
    have hδscale : δ < ‖c‖^(N+1)*δ := by nlinarith
    obtain ⟨L, hδL, hL⟩ := exists_between (lt_min hδε hδscale)
    have hLε : L < ε := lt_of_lt_of_le hL (min_le_left _ _)
    have hLscale : L < ‖c‖^(N+1)*δ := lt_of_lt_of_le hL (min_le_right _ _)
    have hr : 0 < L/2 := by linarith
    have hpc := hthick (L/2) (by linarith)
    have hpa := hpc.joinedIn a₀ (self_subset_thickening hr _ ha₀)
      a₁ (self_subset_thickening hr _ ha₁)
    have hpb := hpc.joinedIn b₀ (self_subset_thickening hr _ hb₀)
      b₁ (self_subset_thickening hr _ hb₁)
    have hsub : thickening (L/2) (attractor h c⁻¹) ⊆ D :=
      (thickening_mono (by linarith : L/2 ≤ ε/2) _).trans hD
    obtain ⟨s, t, he⟩ := hcross hpa.somePath hpb.somePath
      (fun s => hsub (hpa.somePath_mem s)) (fun t => hsub (hpb.somePath_mem t))
    obtain ⟨x, hx, hsx⟩ := mem_thickening_iff.mp (hpa.somePath_mem s)
    obtain ⟨y, hy, hty⟩ := mem_thickening_iff.mp (hpb.somePath_mem t)
    have hsx' : dist x (hpa.somePath s) < L/2 := by rwa [dist_comm]
    have hsy : dist (hpa.somePath s) (y + addressTranslation h a b (N+1) c) < L/2 := by
      rw [he]
      simpa only [dist_add_right] using hty
    have hdist := dist_triangle x (hpa.somePath s)
      (y + addressTranslation h a b (N+1) c)
    have hlower := actual_cylinder_separation hh hc a b ha hb N hmin hx hy
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := hattain
  rw [hδzero, dist_eq_zero] at hxy
  apply attractor_connected_of_adjacent_overlap hz
  refine ⟨x, hx, y, hy, ?_⟩
  simp only [piece, digit, Fin.val_zero, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_sub] at hxy
  linear_combination hxy

/-- The complete analytic and cylinder assembly from primitive robust carrier
data. The four anchors may move with the parameter; the carrier D and the
translation window stay fixed. No connectedness-window or interiority premise
is assumed. Existence of these robust carrier data remains the geometric input. -/
theorem closure_interior_core_of_crossing_carriers {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) (hroot : c ∈ rootClosure (h : ℤ))
    {U D : Set ℂ} (hU : IsOpen U) (hcU : c ∈ U)
    (hUext : ∀ y ∈ U, 1 < ‖y‖)
    (a₀ a₁ b₀ b₁ : ℂ → ℂ) (w : ℂ) {ε η : ℝ} (hη : 0 < η)
    (hD : ∀ y ∈ U, thickening (ε/2) (attractor h y⁻¹) ⊆ D)
    (ha₀ : ∀ y ∈ U, a₀ y ∈ attractor h y⁻¹)
    (ha₁ : ∀ y ∈ U, a₁ y ∈ attractor h y⁻¹)
    (hb₀ : ∀ y ∈ U, b₀ y ∈ attractor h y⁻¹)
    (hb₁ : ∀ y ∈ U, b₁ y ∈ attractor h y⁻¹)
    (hnear : ∀ y ∈ U, ∃ u ∈ attractor h y⁻¹, ∃ v ∈ attractor h y⁻¹,
      dist (piece h y⁻¹ 0 u) (piece h y⁻¹ ⟨1, by omega⟩ v) < ε)
    (hcross : ∀ y ∈ U, ∀ v : ℂ, ‖v-w‖ < η →
      CrossingCarrier D (a₀ y) (a₁ y) (b₀ y) (b₁ y) v) :
    c ∈ closure (interior (coreClosure (h : ℤ))) := by
  obtain ⟨d, hd, hs⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits hh hc).mp hroot
  have hzero : RootSeries.integerDigitFunction d c⁻¹ = 0 := by
    simp only [RootSeries.integerDigitFunction, hs.tsum_eq, sub_self]
  obtain ⟨a, b, ha, hb, hp⟩ := exists_consecutive_prefix_addresses hh d hd
  apply ShiftedPrefix.closure_interior_core_of_prefix_window hh d hd hc hzero
    (-w/2) 0 (half_pos hη) hU hcU hUext
  intro N hN y hy hwindow
  have he : addressTranslation h a b (N+1) y - w =
      -2 * (ShiftedPrefix.prefixTranslation d N y - (-w/2)) := by
    rw [addressTranslation, hp]
    unfold ShiftedPrefix.prefixTranslation
    ring
  have htranslation : ‖addressTranslation h a b (N+1) y - w‖ < η := by
    rw [he, norm_mul]
    norm_num
    linarith
  apply connected_of_cylinder_crossing hh (hUext y hy) a b ha hb N
    (hD y hy) (ha₀ y hy) (ha₁ y hy) (hb₀ y hy) (hb₁ y hy) (hnear y hy)
  exact hcross y hy _ htranslation

end ArithmeticTopology.CylinderCarriers
#print axioms ArithmeticTopology.CylinderCarriers.prefix_cylinder_mem_attractor
#print axioms ArithmeticTopology.CylinderCarriers.actual_cylinder_separation

#print axioms ArithmeticTopology.CylinderCarriers.connected_of_cylinder_crossing

#print axioms ArithmeticTopology.CylinderCarriers.closure_interior_core_of_crossing_carriers
