import ArithmeticTopology.MonicRootSeries
import ArithmeticTopology.ShortChains

/-!
# The actual consecutive-digit attractor

Addresses use the finite alphabet `{-h,-h+2,…,h}`. The range of the
convergent address map is compact and is exactly covered by its affine
pieces. Bounded normalized integer-series witnesses force every pair of
consecutive pieces to overlap, hence force connectedness.
-/
noncomputable section
open Filter Set Metric
open scoped Topology
namespace ArithmeticTopology.ActualAttractor

abbrev Address (h : ℕ) := ℕ → Fin (h + 1)

def digit (h : ℕ) (i : Fin (h + 1)) : ℤ := 2 * (i.val : ℤ) - h

def addressValue (h : ℕ) (z : ℂ) (a : Address h) : ℂ :=
  ∑' k : ℕ, (digit h (a k) : ℂ) * z ^ k

/-- The actual address-series attractor, in the contraction coordinate. -/
def attractor (h : ℕ) (z : ℂ) : Set ℂ := Set.range (addressValue h z)

def piece (h : ℕ) (z : ℂ) (i : Fin (h + 1)) (x : ℂ) : ℂ :=
  (digit h i : ℂ) + z * x

private theorem digit_bound (h : ℕ) (i : Fin (h + 1)) : |digit h i| ≤ (h : ℤ) := by
  have hi : (i.val : ℤ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℤ) ≤ i.val := by positivity
  apply abs_le.mpr
  dsimp [digit]
  constructor <;> omega

private theorem term_bound (h : ℕ) (z : ℂ) (a : Address h) (k : ℕ) :
    ‖(digit h (a k) : ℂ) * z ^ k‖ ≤ (h : ℝ) * ‖z‖ ^ k := by
  rw [norm_mul, Complex.norm_intCast, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) k)
  exact_mod_cast digit_bound h (a k)

private theorem address_summable {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1) (a : Address h) :
    Summable (fun k : ℕ => (digit h (a k) : ℂ) * z ^ k) :=
  Summable.of_norm_bounded _
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (h : ℝ))
    (term_bound h z a)

/-- Compactness is derived from the actual finite address alphabet. -/
theorem addressValue_continuous {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (addressValue h z) := by
  refine continuous_tsum (u := fun k : ℕ => (h : ℝ) * ‖z‖ ^ k) ?_
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (h : ℝ)) ?_
  · intro k
    have hd : Continuous (fun a : Address h => (digit h (a k) : ℂ)) :=
      (continuous_of_discreteTopology : Continuous (fun i : Fin (h + 1) =>
        (digit h i : ℂ))).comp (continuous_apply k)
    exact hd.mul continuous_const
  · intro k a
    exact term_bound h z a k

theorem attractor_isCompact {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    IsCompact (attractor h z) := isCompact_range (addressValue_continuous hz)

theorem attractor_nonempty (h : ℕ) (z : ℂ) : (attractor h z).Nonempty :=
  ⟨addressValue h z (fun _ => 0), ⟨fun _ => 0, rfl⟩⟩

private theorem addressValue_head_tail {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (a : Address h) :
    addressValue h z a = piece h z (a 0) (addressValue h z (fun k => a (k + 1))) := by
  unfold addressValue piece
  rw [(address_summable hz a).tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [pow_succ]
  ring

private theorem addressValue_cons {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (i : Fin (h + 1)) (a : Address h) :
    addressValue h z (fun k => match k with | 0 => i | n + 1 => a n) =
      piece h z i (addressValue h z a) := by
  simpa using addressValue_head_tail hz (fun k => match k with | 0 => i | n + 1 => a n)

/-- Each genuine affine image lies inside the address-series attractor. -/
theorem piece_mem_attractor {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (i : Fin (h + 1)) {x : ℂ} (hx : x ∈ attractor h z) :
    piece h z i x ∈ attractor h z := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨_, addressValue_cons hz i a⟩

/-- Every point has a genuine first digit and a tail address. -/
theorem attractor_self_cover {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    {x : ℂ} (hx : x ∈ attractor h z) :
    ∃ i : Fin (h + 1), ∃ y ∈ attractor h z, piece h z i y = x := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a 0, addressValue h z (fun k => a (k + 1)), ⟨_, rfl⟩,
    (addressValue_head_tail hz a).symm⟩

private theorem piece_dist (h : ℕ) (z : ℂ) (i : Fin (h + 1)) (x y : ℂ) :
    dist (piece h z i x) (piece h z i y) = ‖z‖ * dist x y := by
  simp only [piece, dist_eq_norm]
  rw [show (digit h i : ℂ) + z * x - ((digit h i : ℂ) + z * y) = z * (x - y) by ring]
  exact norm_mul _ _

private theorem consecutive_dist (h : ℕ) (z : ℂ) (i : Fin h) (x y : ℂ) :
    dist (piece h z i.castSucc x) (piece h z i.succ y) = ‖z * (x-y) - 2‖ := by
  simp only [piece, digit, Fin.coe_castSucc, Fin.val_succ, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, dist_eq_norm]
  congr 1
  ring

private def subtypePiece {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (i : Fin (h + 1)) (x : attractor h z) : attractor h z :=
  ⟨piece h z i x.val, piece_mem_attractor hz i x.property⟩

/-- The abstract finite-depth chain theorem specializes to the genuine
attractor, with its attained adjacent gap and no abstract geometric input. -/
theorem actual_attractor_short_chains {h : ℕ} (hh : 1 ≤ h) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧
      (∃ x ∈ attractor h z, ∃ y ∈ attractor h z,
        dist (piece h z 0 x) (piece h z ⟨1, by omega⟩ y) = δ) ∧
      (∀ x ∈ attractor h z, ∀ y ∈ attractor h z,
        δ ≤ dist (piece h z 0 x) (piece h z ⟨1, by omega⟩ y)) ∧
      ∀ τ : ℝ, 0 < τ → ∀ x y : attractor h z,
        Relation.ReflTransGen (fun a b : attractor h z => dist a b < δ + τ) x y := by
  letI : CompactSpace (attractor h z) := isCompact_iff_compactSpace.mp (attractor_isCompact hz)
  letI : Nonempty (attractor h z) := (attractor_nonempty h z).to_subtype
  have hcontract : ∀ i (x y : attractor h z),
      dist (subtypePiece hz i x) (subtypePiece hz i y) ≤ ‖z‖ * dist x y := by
    intro i x y
    exact (piece_dist h z i x.val y.val).le
  have hcover : ∀ x : attractor h z, ∃ i y, subtypePiece hz i y = x := by
    intro x
    obtain ⟨i, y, hy, he⟩ := attractor_self_cover hz x.property
    exact ⟨i, ⟨y, hy⟩, Subtype.ext he⟩
  have hgap : ∀ i : Fin h, ∀ x y : attractor h z,
      dist (subtypePiece hz i.castSucc x) (subtypePiece hz i.succ y) =
      dist (subtypePiece hz 0 x) (subtypePiece hz ⟨1, by omega⟩ y) := by
    intro i x y
    change dist (piece h z i.castSucc x.val) (piece h z i.succ y.val) = _
    rw [consecutive_dist]
    exact (consecutive_dist h z ⟨0, by omega⟩ x.val y.val).symm
  obtain ⟨δ, hδ, ⟨x, y, hxy⟩, hmin, hchain⟩ :=
    ShortChains.compact_ordered_short_chains hh (subtypePiece hz)
      (norm_nonneg z) hz hcontract hcover hgap
  exact ⟨δ, hδ, ⟨x.val, x.property, y.val, y.property, hxy⟩,
    (fun x hx y hy => hmin ⟨x, hx⟩ ⟨y, hy⟩), hchain⟩

private theorem digit_difference_surjective {h : ℕ} {d : ℤ} (hd : |d| ≤ (h : ℤ)) :
    ∃ i j : Fin (h + 1), digit h i - digit h j = 2 * d := by
  rcases abs_le.mp hd with ⟨hlo, hhi⟩
  by_cases hd0 : 0 ≤ d
  · have hnat : d.toNat ≤ h := by exact_mod_cast (show (d.toNat : ℤ) ≤ h by simpa [Int.toNat_of_nonneg hd0] using hhi)
    refine ⟨⟨d.toNat, by omega⟩, 0, ?_⟩
    simp only [digit, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub]
    rw [Int.toNat_of_nonneg hd0]
    ring
  · have hdneg : 0 ≤ -d := by omega
    have hnat : (-d).toNat ≤ h := by
      exact_mod_cast (show (((-d).toNat : ℕ) : ℤ) ≤ h by simpa [Int.toNat_of_nonneg hdneg] using (show -d ≤ (h : ℤ) by omega))
    refine ⟨0, ⟨(-d).toNat, by omega⟩, ?_⟩
    simp only [digit, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub]
    rw [Int.toNat_of_nonneg hdneg]
    ring

private theorem address_difference_sum {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (a b : Address h) :
    z * (addressValue h z a - addressValue h z b) =
      ∑' k : ℕ, ((digit h (a k) - digit h (b k) : ℤ) : ℂ) * z^(k+1) := by
  unfold addressValue
  rw [← (address_summable hz a).tsum_sub (address_summable hz b), ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Int.cast_sub, pow_succ]
  ring

/-- Address differences realize every bounded integer sequence, coordinate by
coordinate. Thus a normalized series zero gives an actual adjacent overlap. -/
theorem hasSum_digits_implies_adjacent_overlap {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (d : ℕ → ℤ) (hd : ∀ k, |d k| ≤ (h : ℤ))
    (hs : HasSum (fun k => (d k : ℂ) * z^(k+1)) 1) :
    ∃ x ∈ attractor h z, ∃ y ∈ attractor h z, z * (x - y) = 2 := by
  choose a b hab using fun k => digit_difference_surjective (hd k)
  refine ⟨addressValue h z a, ⟨a, rfl⟩, addressValue h z b, ⟨b, rfl⟩, ?_⟩
  rw [address_difference_sum hz a b]
  calc
    (∑' k : ℕ, ((digit h (a k) - digit h (b k) : ℤ) : ℂ) * z^(k+1)) =
      ∑' k : ℕ, 2 * ((d k : ℂ) * z^(k+1)) := by
        apply tsum_congr
        intro k
        rw [hab k, Int.cast_mul, Int.cast_ofNat]
        ring
    _ = 2 := by rw [tsum_mul_left, hs.tsum_eq, mul_one]

/-- The adjacent-overlap equation is equivalent to a normalized bounded
integer-series equation; both directions use genuine digit addresses. -/
theorem adjacent_overlap_iff_hasSum_digits {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    (∃ x ∈ attractor h z, ∃ y ∈ attractor h z, z * (x - y) = 2) ↔
      ∃ d : ℕ → ℤ, (∀ k, |d k| ≤ (h : ℤ)) ∧
        HasSum (fun k => (d k : ℂ) * z^(k+1)) 1 := by
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, hxy⟩
    let d : ℕ → ℤ := fun k => ((a k).val : ℤ) - ((b k).val : ℤ)
    have hd : ∀ k, |d k| ≤ (h : ℤ) := by
      intro k
      have ha : ((a k).val : ℤ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ (a k).isLt
      have hb : ((b k).val : ℤ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ (b k).isLt
      have ha0 : (0 : ℤ) ≤ (a k).val := by positivity
      have hb0 : (0 : ℤ) ≤ (b k).val := by positivity
      apply abs_le.mpr
      dsimp [d]
      omega
    refine ⟨d, hd, ?_⟩
    have hs := (MonicRootSeries.bounded_terms_summable d hd hz).hasSum
    have he : z * (addressValue h z a - addressValue h z b) =
        2 * (∑' k : ℕ, (d k : ℂ) * z^(k+1)) := by
      rw [address_difference_sum hz a b, ← tsum_mul_left]
      apply tsum_congr
      intro k
      simp only [digit, d, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      ring
    have ht : (∑' k : ℕ, (d k : ℂ) * z^(k+1)) = 1 := by
      apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
      rw [← he, hxy, mul_one]
    rwa [ht] at hs
  · rintro ⟨d, hd, hs⟩
    exact hasSum_digits_implies_adjacent_overlap hz d hd hs

/-- Consecutive overlaps imply connectedness of the actual compact attractor.
Compactness, self-cover, contraction, and the ordered bridges are all proved. -/
theorem attractor_connected_of_adjacent_overlap {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (hov : ∃ x ∈ attractor h z, ∃ y ∈ attractor h z, z * (x - y) = 2) :
    IsConnected (attractor h z) := by
  letI : CompactSpace (attractor h z) := isCompact_iff_compactSpace.mp (attractor_isCompact hz)
  letI : Nonempty (attractor h z) := (attractor_nonempty h z).to_subtype
  apply isConnected_iff_connectedSpace.mpr
  apply ShortChains.connectedSpace_of_zero_adjacent_gap (subtypePiece hz)
    (norm_nonneg z) hz
  · intro i x y
    exact (piece_dist h z i x.val y.val).le
  · intro x
    obtain ⟨i, y, hy, he⟩ := attractor_self_cover hz x.property
    exact ⟨i, ⟨y, hy⟩, Subtype.ext he⟩
  · intro i
    obtain ⟨x, hx, y, hy, hxy⟩ := hov
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
    change dist (piece h z i.castSucc x) (piece h z i.succ y) ≤ 0
    rw [consecutive_dist, hxy, sub_self, norm_zero]

/-- A normalized bounded integer series witness forces connectedness of the
actual collinear IFS attractor, without an assumed graph criterion. -/
theorem attractor_connected_of_hasSum_digits {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (d : ℕ → ℤ) (hd : ∀ k, |d k| ≤ (h : ℤ))
    (hs : HasSum (fun k => (d k : ℂ) * z^(k+1)) 1) :
    IsConnected (attractor h z) :=
  attractor_connected_of_adjacent_overlap hz
    (hasSum_digits_implies_adjacent_overlap hz d hd hs)

/-- The exterior monic root closure is exactly the actual consecutive-piece
intersection locus, preserving the original alphabet and parameter. -/
theorem exterior_monicRootClosure_iff_adjacent_overlap {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) :
    c ∈ MonicApproximation.monicRootClosure (h : ℤ) ↔
      ∃ x ∈ attractor h c⁻¹, ∃ y ∈ attractor h c⁻¹, c⁻¹ * (x - y) = 2 := by
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  exact (MonicRootSeries.exterior_monicRootClosure_iff_hasSum_digits hh' hc).trans
    (adjacent_overlap_iff_hasSum_digits hz).symm

/-- Every exterior point in the monic root closure yields a connected actual
attractor with exactly the same height and inverse parameter. -/
theorem exterior_monicRootClosure_implies_connected {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) (hroot : c ∈ MonicApproximation.monicRootClosure (h : ℤ)) :
    IsConnected (attractor h c⁻¹) := by
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  obtain ⟨d, hd, hs⟩ := MonicRootSeries.exterior_monicRootClosure_hasSum_digits hh' hc hroot
  exact attractor_connected_of_hasSum_digits
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc) d hd hs

end ArithmeticTopology.ActualAttractor

#print axioms ArithmeticTopology.ActualAttractor.addressValue_continuous
#print axioms ArithmeticTopology.ActualAttractor.attractor_isCompact
#print axioms ArithmeticTopology.ActualAttractor.attractor_nonempty
#print axioms ArithmeticTopology.ActualAttractor.piece_mem_attractor
#print axioms ArithmeticTopology.ActualAttractor.attractor_self_cover
#print axioms ArithmeticTopology.ActualAttractor.actual_attractor_short_chains
#print axioms ArithmeticTopology.ActualAttractor.hasSum_digits_implies_adjacent_overlap
#print axioms ArithmeticTopology.ActualAttractor.adjacent_overlap_iff_hasSum_digits
#print axioms ArithmeticTopology.ActualAttractor.attractor_connected_of_adjacent_overlap
#print axioms ArithmeticTopology.ActualAttractor.attractor_connected_of_hasSum_digits
#print axioms ArithmeticTopology.ActualAttractor.exterior_monicRootClosure_iff_adjacent_overlap
#print axioms ArithmeticTopology.ActualAttractor.exterior_monicRootClosure_implies_connected
