import ArithmeticTopology.AttractorConverse
import ArithmeticTopology.ContinuumCrossing

noncomputable section
open Set
namespace ArithmeticTopology.ConsecutiveTranslates

/-- Horizontal translation in real plane coordinates. -/
def translate (t : ℝ) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1 + t, p.2)) '' K

private theorem translate_continuous (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => (p.1 + t, p.2)) :=
  (continuous_fst.add continuous_const).prodMk continuous_snd

/-- A plane continuum that meets an integer horizontal translate meets the
nearest horizontal translate. Strong induction reduces the translate gap
using the rectangle-crossing theorem for actual compact continua. -/
theorem adjacent_translate_overlap {K : Set (ℝ × ℝ)} (hKc : IsCompact K)
    (hK : IsConnected K) {m : ℕ} (hm : 1 ≤ m)
    (hov : (K ∩ translate (2 * (m : ℝ)) K).Nonempty) :
    (K ∩ translate 2 K).Nonempty := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · simpa [hm1] using hov
    have hm2 : 2 ≤ m := by omega
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    obtain ⟨pₗ, hpₗ, hminx⟩ := hKc.exists_isMinOn hK.nonempty continuous_fst.continuousOn
    obtain ⟨pᵣ, hpᵣ, hmaxx⟩ := hKc.exists_isMaxOn hK.nonempty continuous_fst.continuousOn
    obtain ⟨pᵦ, hpᵦ, hminy⟩ := hKc.exists_isMinOn hK.nonempty continuous_snd.continuousOn
    obtain ⟨pₜ, hpₜ, hmaxy⟩ := hKc.exists_isMaxOn hK.nonempty continuous_snd.continuousOn
    have hbounds : ∀ p ∈ K, pₗ.1 ≤ p.1 ∧ p.1 ≤ pᵣ.1 ∧ pᵦ.2 ≤ p.2 ∧ p.2 ≤ pₜ.2 := by
      intro p hp
      exact ⟨hminx hp, hmaxx hp, hminy hp, hmaxy hp⟩
    let H := K ∪ translate (2 * (m : ℝ)) K
    let L := translate 2 K
    have hHc : IsCompact H := hKc.union (hKc.image (translate_continuous _))
    have hLc : IsCompact L := hKc.image (translate_continuous 2)
    have hH : IsConnected H := hK.union hov (hK.image _ (translate_continuous _).continuousOn)
    have hL : IsConnected L := hK.image _ (translate_continuous 2).continuousOn
    have hHR : H ⊆ Set.Icc (pₗ.1, pᵦ.2) (pᵣ.1 + 2 * (m : ℝ), pₜ.2) := by
      intro p hp
      rcases hp with hp | ⟨q, hq, rfl⟩
      · obtain ⟨hxl, hxr, hyb, hyt⟩ := hbounds p hp
        exact ⟨⟨hxl, hyb⟩, ⟨by dsimp; linarith, hyt⟩⟩
      · obtain ⟨hxl, hxr, hyb, hyt⟩ := hbounds q hq
        exact ⟨⟨by dsimp; linarith, hyb⟩, ⟨by dsimp; linarith, hyt⟩⟩
    have hLR : L ⊆ Set.Icc (pₗ.1, pᵦ.2) (pᵣ.1 + 2 * (m : ℝ), pₜ.2) := by
      rintro p ⟨q, hq, rfl⟩
      obtain ⟨hxl, hxr, hyb, hyt⟩ := hbounds q hq
      exact ⟨⟨by dsimp; linarith, hyb⟩, ⟨by dsimp; linarith, hyt⟩⟩
    have hleft : ∃ p ∈ H, p.1 = pₗ.1 := ⟨pₗ, Or.inl hpₗ, rfl⟩
    have hright : ∃ p ∈ H, p.1 = pᵣ.1 + 2 * (m : ℝ) :=
      ⟨(pᵣ.1 + 2 * (m : ℝ), pᵣ.2), Or.inr ⟨pᵣ, hpᵣ, rfl⟩, rfl⟩
    have hbottom : ∃ p ∈ L, p.2 = pᵦ.2 := ⟨(pᵦ.1 + 2, pᵦ.2), ⟨pᵦ, hpᵦ, rfl⟩, rfl⟩
    have htop : ∃ p ∈ L, p.2 = pₜ.2 := ⟨(pₜ.1 + 2, pₜ.2), ⟨pₜ, hpₜ, rfl⟩, rfl⟩
    obtain ⟨p, hpH, hpL⟩ := ContinuumCrossing.continua_cross_in_rectangle
      hHc hLc hH hL hHR hLR hleft hright hbottom htop
    rcases hpH with hpK | hpM
    · exact ⟨p, hpK, hpL⟩
    · obtain ⟨q, hq, hqp⟩ := hpL
      obtain ⟨r, hr, hrp⟩ := hpM
      have hcoords : (q.1 + 2, q.2) = (r.1 + 2 * (m : ℝ), r.2) := hqp.trans hrp.symm
      have hfst := congrArg Prod.fst hcoords
      have hsnd := congrArg Prod.snd hcoords
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      have hsmall : (K ∩ translate (2 * ((m-1 : ℕ) : ℝ)) K).Nonempty := by
        refine ⟨q, hq, r, hr, ?_⟩
        apply Prod.ext
        · dsimp at hfst ⊢
          rw [hcast]
          linarith
        · exact hsnd.symm
      exact ih (m-1) (by omega) (by omega) hsmall

/-- Complex-coordinate form of the consecutive-translate theorem. -/
theorem complex_adjacent_translate_overlap {K : Set ℂ} (hKc : IsCompact K)
    (hK : IsConnected K) {m : ℕ} (hm : 1 ≤ m)
    (hov : (K ∩ (fun w : ℂ => w + 2 * (m : ℂ)) '' K).Nonempty) :
    (K ∩ (fun w : ℂ => w + 2) '' K).Nonempty := by
  let f : ℂ → ℝ × ℝ := fun w => (w.re, w.im)
  have hf : Continuous f := Complex.continuous_re.prodMk Complex.continuous_im
  have hreal : (f '' K ∩ translate (2 * (m : ℝ)) (f '' K)).Nonempty := by
    obtain ⟨x, hx, y, hy, hyx⟩ := hov
    refine ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, ?_⟩
    apply Prod.ext
    · simpa [f] using congrArg Complex.re hyx
    · simpa [f] using congrArg Complex.im hyx
  obtain ⟨p, ⟨x, hx, hxp⟩, q, ⟨y, hy, hyq⟩, hqp⟩ :=
    adjacent_translate_overlap (hKc.image hf) (hK.image f hf.continuousOn) hm hreal
  refine ⟨x, hx, y, hy, ?_⟩
  have he : ((f y).1 + 2, (f y).2) = f x := by
    rw [hyq]
    exact hqp.trans hxp.symm
  apply Complex.ext
  · simpa [f] using congrArg Prod.fst he
  · simpa [f] using congrArg Prod.snd he

end ArithmeticTopology.ConsecutiveTranslates

namespace ArithmeticTopology.ActualAttractor

/-- Connectedness of the actual attractor forces an adjacent-piece overlap.
The proof includes compact separation and the planar translate-gap reduction. -/
theorem connected_attractor_adjacent_overlap {h : ℕ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1) (hc : IsConnected (attractor h z)) :
    ∃ x ∈ attractor h z, ∃ y ∈ attractor h z, z * (x-y) = 2 := by
  obtain ⟨i, x, hx, y, hy, hxy⟩ := connected_attractor_first_piece_intersection hh hz hc
  let K : Set ℂ := (fun w : ℂ => z*w) '' attractor h z
  have hmap : Continuous (fun w : ℂ => z*w) := continuous_const.mul continuous_id
  have hKc : IsCompact K := (attractor_isCompact hz).image hmap
  have hK : IsConnected K := hc.image _ hmap.continuousOn
  have hov : (K ∩ (fun w : ℂ => w + 2 * ((i.val+1 : ℕ) : ℂ)) '' K).Nonempty := by
    refine ⟨z*x, ⟨x, hx, rfl⟩, z*y, ⟨y, hy, rfl⟩, ?_⟩
    change (digit h 0 : ℂ) + z*x = (digit h i.succ : ℂ) + z*y at hxy
    have hd : (digit h i.succ : ℂ) - (digit h 0 : ℂ) = 2 * ((i.val+1 : ℕ) : ℂ) := by
      simp only [digit, Fin.val_zero, Fin.val_succ, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
        Int.cast_add, Int.cast_one]
      ring
    calc
      z*y + 2 * ((i.val+1 : ℕ) : ℂ) = z*y + ((digit h i.succ : ℂ) - (digit h 0 : ℂ)) := by rw [hd]
      _ = ((digit h i.succ : ℂ) + z*y) - (digit h 0 : ℂ) := by ring
      _ = ((digit h 0 : ℂ) + z*x) - (digit h 0 : ℂ) := by rw [← hxy]
      _ = z*x := by ring
  obtain ⟨w, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, he⟩ :=
    ConsecutiveTranslates.complex_adjacent_translate_overlap hKc hK (by omega : 1 ≤ i.val+1) hov
  change z*b + 2 = z*a at he
  refine ⟨a, ha, b, hb, ?_⟩
  calc
    z*(a-b) = z*a-z*b := by ring
    _ = 2 := by rw [← he]; ring

/-- Full address-series connectedness criterion for the genuine consecutive
collinear IFS, with no geometric hypotheses left over. -/
theorem attractor_connected_iff_hasSum_digits {h : ℕ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1) :
    IsConnected (attractor h z) ↔ ∃ d : ℕ → ℤ, (∀ k, |d k| ≤ (h : ℤ)) ∧
      HasSum (fun k => (d k : ℂ) * z^(k+1)) 1 := by
  constructor
  · intro hc
    exact (adjacent_overlap_iff_hasSum_digits hz).mp (connected_attractor_adjacent_overlap hh hz hc)
  · rintro ⟨d, hd, hs⟩
    exact attractor_connected_of_hasSum_digits hz d hd hs

/-- Exact identification of the exterior monic bounded-height root closure
with the connectedness locus of the actual collinear IFS. -/
theorem exterior_monicRootClosure_iff_connected_attractor {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) :
    c ∈ MonicApproximation.monicRootClosure (h : ℤ) ↔ IsConnected (attractor h c⁻¹) := by
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  exact (MonicRootSeries.exterior_monicRootClosure_iff_hasSum_digits hh' hc).trans
    (attractor_connected_iff_hasSum_digits hh hz).symm

end ArithmeticTopology.ActualAttractor

#print axioms ArithmeticTopology.ConsecutiveTranslates.adjacent_translate_overlap
#print axioms ArithmeticTopology.ConsecutiveTranslates.complex_adjacent_translate_overlap
#print axioms ArithmeticTopology.ActualAttractor.connected_attractor_adjacent_overlap
#print axioms ArithmeticTopology.ActualAttractor.attractor_connected_iff_hasSum_digits
#print axioms ArithmeticTopology.ActualAttractor.exterior_monicRootClosure_iff_connected_attractor
