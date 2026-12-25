import ArithmeticTopology.IteratedDisks
import ArithmeticTopology.ConsecutiveTranslates
import ArithmeticTopology.MonicReduction

/-! The normalized-series annulus and whole-plane monic reduction, proved
from the actual consecutive-digit attractor, finite disk approximations,
planar area scaling, and continuum crossing. -/
noncomputable section
open Set Metric
namespace ArithmeticTopology.Annulus
open ActualAttractor IteratedDisks

/-- For an actual finite family of consecutive translated copies of a
continuum, any two-piece overlap makes the entire union connected. -/
theorem step_connected_of_some_overlap {h : ℕ} {z : ℂ} {K : Set ℂ}
    (hKc : IsCompact K) (hK : IsConnected K)
    (hov : ∃ i j : Fin (h+1), i ≠ j ∧
      ((piece h z i '' K) ∩ (piece h z j '' K)).Nonempty) :
    IsConnected (step h z K) := by
  have hLc : IsCompact ((fun w : ℂ => z*w) '' K) := hKc.image (by fun_prop)
  have hL : IsConnected ((fun w : ℂ => z*w) '' K) := hK.image _ (by fun_prop)
  obtain ⟨m,hm,hmultiple⟩ := piece_overlap_translate_multiple hov
  have hadj := ConsecutiveTranslates.complex_adjacent_translate_overlap hLc hL hm hmultiple
  exact step_connected_of_adjacent_equation hK (adjacent_translate_overlap_equation hadj)

/-- Every concrete finite disk approximation is connected above the planar
area threshold. -/
theorem disks_connected_of_area_expansion {h : ℕ} {z : ℂ} (hz0 : z ≠ 0)
    {R : ℝ} (hR : 0 < R) (hinv : (h : ℝ)+‖z‖*R ≤ R)
    (hexp : 1 < ((h+1 : ℕ) : ℝ)*‖z‖^2) (n : ℕ) :
    IsConnected (disks h z R n) := by
  induction n with
  | zero =>
    exact (convex_closedBall (0 : ℂ) R).isConnected ⟨0,by simpa using hR.le⟩
  | succ n ih =>
    exact step_connected_of_some_overlap (disks_isCompact h z R n) ih
      (disks_piece_overlap hz0 hR hinv hexp n)

/-- The actual attractor is connected whenever its similarity pieces have
combined planar area multiplier greater than one. -/
theorem attractor_connected_of_area_expansion {h : ℕ} {z : ℂ}
    (hz : ‖z‖ < 1) (hexp : 1 < ((h+1 : ℕ) : ℝ)*‖z‖^2) :
    IsConnected (attractor h z) := by
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at hexp
  obtain ⟨R,hR,hcontains,hinv⟩ := exists_invariant_disk h hz
  apply AreaObstruction.connected_of_arbitrarily_close_connected_supersets
    (attractor_isCompact hz) (attractor_nonempty h z)
  intro ε hε
  obtain ⟨n,hn⟩ := exists_disks_subset_cthickening hz hcontains hε
  exact ⟨disks h z R n,disks_connected_of_area_expansion hz0 hR hinv hexp n,
    attractor_subset_disks hz hcontains n,hn⟩

/-- Every point in the strict exterior annulus has an actual normalized
bounded-integer series; there is no remaining geometric premise. -/
theorem normalized_series_annulus {h : ℕ} (hh : 1 ≤ h) :
    MonicReduction.NormalizedSeriesAnnulus h := by
  intro c hc hrad
  have hc0 : c ≠ 0 := by intro he; norm_num [he] at hc
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  have hexp : 1 < ((h+1 : ℕ) : ℝ)*‖c⁻¹‖^2 := by
    rw [norm_inv, inv_pow, ← div_eq_mul_inv]
    apply (lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hc0) 2)).mpr
    simpa only [Nat.cast_add, Nat.cast_one, one_mul] using hrad
  exact (ActualAttractor.attractor_connected_iff_hasSum_digits hh hz).mp
    (attractor_connected_of_area_expansion hz hexp)

/-- Monic and unrestricted full root closures agree on the whole complex
plane, at every positive integer height. -/
theorem whole_plane_monicRootClosure_eq {h : ℕ} (hh : 1 ≤ h) :
    MonicApproximation.monicRootClosure (h : ℤ) = rootClosure (h : ℤ) :=
  MonicReduction.monicRootClosure_eq_of_annulus hh (normalized_series_annulus hh)

/-- The same unconditional whole-plane equality holds for the nonreal-root
closures, including their real accumulation points. -/
theorem whole_plane_monicCoreClosure_eq {h : ℕ} (hh : 1 ≤ h) :
    MonicApproximation.monicCoreClosure (h : ℤ) = coreClosure (h : ℤ) :=
  MonicReduction.monicCoreClosure_eq_of_annulus hh (normalized_series_annulus hh)

/-- The actual unrestricted exterior root closure is exactly the normalized
bounded-integer series locus. -/
theorem exterior_rootClosure_iff_hasSum_digits {h : ℕ} (hh : 1 ≤ h)
    {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ rootClosure (h : ℤ) ↔
      ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
        HasSum (fun n => (d n : ℂ)*(z⁻¹)^(n+1)) 1 :=
  MonicReduction.exterior_rootClosure_iff_hasSum_digits_of_annulus hh
    (normalized_series_annulus hh) hz

end ArithmeticTopology.Annulus

#print axioms ArithmeticTopology.Annulus.step_connected_of_some_overlap
#print axioms ArithmeticTopology.Annulus.disks_connected_of_area_expansion
#print axioms ArithmeticTopology.Annulus.attractor_connected_of_area_expansion
#print axioms ArithmeticTopology.Annulus.normalized_series_annulus
#print axioms ArithmeticTopology.Annulus.whole_plane_monicRootClosure_eq
#print axioms ArithmeticTopology.Annulus.whole_plane_monicCoreClosure_eq
#print axioms ArithmeticTopology.Annulus.exterior_rootClosure_iff_hasSum_digits
