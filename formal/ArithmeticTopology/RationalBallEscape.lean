import ArithmeticTopology.RationalEscapeChecker

/-! Exact uniform finite-prefix certificates for closed parameter disks.
Rational center/radius arithmetic encloses every perturbed inverse state.
An accepted tree excludes every actual root-closure point in the whole disk. -/

namespace ArithmeticTopology.RationalBallEscape
open RationalEscapeChecker

def l1 (s : QPoint) : ℚ := |s.1|+|s.2|

def nextRadius (c s : QPoint) (δ ε : ℚ) : ℚ :=
  δ*(l1 s+ε)+l1 c*ε

private theorem l1_nonneg (s : QPoint) : 0 ≤ l1 s :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem norm_embed_le (s : QPoint) : ‖embed s‖ ≤ (l1 s : ℝ) := by
  simpa [embed, l1, norm_mul] using
    norm_add_le (s.1 : ℂ) ((s.2 : ℂ)*Complex.I)

/-- The rational error update bounds every genuine inverse digit step. -/
theorem step_error {c z : ℂ} (C S : QPoint) {δ ε : ℚ}
    (hδ : 0 ≤ δ) (_hε : 0 ≤ ε)
    (hc : ‖c-embed C‖ ≤ (δ : ℝ)) (hz : ‖z-embed S‖ ≤ (ε : ℝ)) (d : ℤ) :
    ‖(c*z-(d : ℂ))-embed (step C S d)‖ ≤ (nextRadius C S δ ε : ℝ) := by
  have hδr : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hCr : (0 : ℝ) ≤ l1 C := by exact_mod_cast l1_nonneg C
  have hzn : ‖z‖ ≤ (l1 S : ℝ)+(ε : ℝ) := by
    calc
      ‖z‖ = ‖embed S+(z-embed S)‖ := by congr 1; ring
      _ ≤ ‖embed S‖+‖z-embed S‖ := norm_add_le _ _
      _ ≤ (l1 S : ℝ)+(ε : ℝ) := add_le_add (norm_embed_le S) hz
  rw [embed_step]
  calc
    ‖(c*z-(d : ℂ))-(embed C*embed S-(d : ℂ))‖ =
        ‖(c-embed C)*z+embed C*(z-embed S)‖ := by congr 1; ring
    _ ≤ ‖(c-embed C)*z‖+‖embed C*(z-embed S)‖ := norm_add_le _ _
    _ = ‖c-embed C‖*‖z‖+‖embed C‖*‖z-embed S‖ := by rw [norm_mul,norm_mul]
    _ ≤ (δ : ℝ)*((l1 S : ℝ)+(ε : ℝ))+(l1 C : ℝ)*(ε : ℝ) :=
      add_le_add (mul_le_mul hc hzn (norm_nonneg _) hδr)
        (mul_le_mul (norm_embed_le C) hz (norm_nonneg _) hCr)
    _ = (nextRadius C S δ ε : ℝ) := by norm_num [nextRadius]

/-- A finite complete digit tree with rational radius propagation. -/
def check (h : ℕ) (c : QPoint) (B δ : ℚ) : ℕ → QPoint → ℚ → Bool
  | 0, s, ε => decide ((B+ε)^2 < sqNorm s)
  | N+1, s, ε => decide ((B+ε)^2 < sqNorm s) ||
      (List.range (2*h+1)).all (fun k =>
        check h c B δ N (step c s ((k : ℤ)-h)) (nextRadius c s δ ε))

/-- Acceptance is sound simultaneously for every parameter in the specified
disk and every current state in its propagated error disk. -/
theorem check_sound {h : ℕ} {C : QPoint} {B δ : ℚ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) {c : ℂ} (hc : ‖c-embed C‖ ≤ (δ : ℝ))
    (N : ℕ) (S : QPoint) {ε : ℚ} (hε : 0 ≤ ε) {z : ℂ}
    (hz : ‖z-embed S‖ ≤ (ε : ℝ)) (ha : check h C B δ N S ε = true) :
    FinitePrefixExclusion.Escapes h c (B : ℝ) N z := by
  have leaf (S : QPoint) (ε : ℚ) (hε : 0 ≤ ε) (z : ℂ)
      (hz : ‖z-embed S‖ ≤ (ε : ℝ)) (he : (B+ε)^2 < sqNorm S) :
      (B : ℝ) < ‖z‖ := by
    have hs : ((B : ℝ)+(ε : ℝ))^2 < ‖embed S‖^2 := by
      rw [sq_norm_embed]; exact_mod_cast he
    have hbe : (0 : ℝ) ≤ (B : ℝ)+(ε : ℝ) := by exact_mod_cast add_nonneg hB hε
    have hlow : (B : ℝ)+(ε : ℝ) < ‖embed S‖ := by
      nlinarith [norm_nonneg (embed S)]
    have hup : ‖embed S‖ ≤ ‖z‖+(ε : ℝ) := by
      calc
        ‖embed S‖ = ‖z+(embed S-z)‖ := by congr 1; ring
        _ ≤ ‖z‖+‖embed S-z‖ := norm_add_le _ _
        _ ≤ ‖z‖+(ε : ℝ) := by rw [norm_sub_rev]; exact add_le_add_left hz _
    linarith
  induction N generalizing S ε z with
  | zero => exact leaf S ε hε z hz (of_decide_eq_true ha)
  | succ N ih =>
    rcases Bool.or_eq_true_iff.mp ha with he | he
    · exact Or.inl (leaf S ε hε z hz (of_decide_eq_true he))
    · apply Or.inr
      intro d
      let k : ℕ := (d.val+(h : ℤ)).toNat
      have hlo := d.property.1
      have hhi := d.property.2
      have hk : k < 2*h+1 := by dsimp [k]; omega
      have hkd : (k : ℤ)-(h : ℤ)=d.val := by dsimp [k]; omega
      have ht := List.all_eq_true.mp he k (List.mem_range.mpr hk)
      rw [hkd] at ht
      have he0 : 0 ≤ nextRadius C S δ ε := by
        exact add_nonneg (mul_nonneg hδ (add_nonneg (l1_nonneg S) hε))
          (mul_nonneg (l1_nonneg C) hε)
      exact ih (step C S d.val) he0 (step_error C S hδ hε hc hz d.val) ht

/-- A checked rational disk is disjoint from the actual unrestricted root
closure. The hypotheses are rational arithmetic plus checker acceptance. -/
theorem checked_disk_disjoint_rootClosure {h : ℕ} (hh : 1 ≤ h)
    {C : QPoint} {B δ ρ : ℚ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hρ : 1 < ρ)
    (hcenter : (ρ+δ)^2 < sqNorm C) (hbudget : (h : ℚ) ≤ B*(ρ-1))
    {N : ℕ} (ha : check h C B δ N (1,0) 0 = true) :
    Disjoint (Metric.closedBall (embed C) (δ : ℝ)) (rootClosure (h : ℤ)) := by
  apply Set.disjoint_left.mpr
  intro c hc hr
  have hdist : ‖c-embed C‖ ≤ (δ : ℝ) := by simpa [dist_eq_norm] using hc
  have hρr : (1 : ℝ) < ρ := by exact_mod_cast hρ
  have hδr : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hBreal : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have hn : (ρ : ℝ)+(δ : ℝ) < ‖embed C‖ := by
    have hs : ((ρ : ℝ)+(δ : ℝ))^2 < ‖embed C‖^2 := by
      rw [sq_norm_embed]; exact_mod_cast hcenter
    nlinarith [norm_nonneg (embed C)]
  have hup : ‖embed C‖ ≤ ‖c‖+(δ : ℝ) := by
    calc
      ‖embed C‖ = ‖c+(embed C-c)‖ := by congr 1; ring
      _ ≤ ‖c‖+‖embed C-c‖ := norm_add_le _ _
      _ ≤ ‖c‖+(δ : ℝ) := by rw [norm_sub_rev]; exact add_le_add_left hdist _
  have hcn : (ρ : ℝ) < ‖c‖ := by linarith
  have hce : 1 < ‖c‖ := hρr.trans hcn
  have hb : (h : ℝ)/(‖c‖-1) ≤ (B : ℝ) := by
    apply (div_le_iff₀ (sub_pos.mpr hce)).mpr
    have hbr : (h : ℝ) ≤ (B : ℝ)*((ρ : ℝ)-1) := by exact_mod_cast hbudget
    exact hbr.trans (mul_le_mul_of_nonneg_left (by linarith) hBreal)
  have he : FinitePrefixExclusion.Escapes h c (B : ℝ) N 1 :=
    check_sound hB hδ hdist N (1,0) (by norm_num) (by norm_num [embed]) ha
  exact FinitePrefixExclusion.escapes_not_mem_rootClosure hh hce hb he hr

/-- These disks also exclude the actual core, including real limit points. -/
theorem checked_disk_disjoint_core {h : ℕ} (hh : 1 ≤ h)
    {C : QPoint} {B δ ρ : ℚ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hρ : 1 < ρ)
    (hcenter : (ρ+δ)^2 < sqNorm C) (hbudget : (h : ℚ) ≤ B*(ρ-1))
    {N : ℕ} (ha : check h C B δ N (1,0) 0 = true) :
    Disjoint (Metric.closedBall (embed C) (δ : ℝ)) (coreClosure (h : ℤ)) :=
  (checked_disk_disjoint_rootClosure hh hB hδ hρ hcenter hbudget ha).mono_right
    (GeometricInputs.core_subset_rootClosure _)

/-- Exact depth-two validation of a positive-radius parameter disk. -/
theorem height_one_disk_check : check 1 (3/2,1) 2 (1/1000) 2 (1,0) 0 = true := by
  norm_num [check, step, sqNorm, nextRadius, l1, List.range_succ, abs_div]

/-- An entire rational disk, not just its center, misses the true root closure. -/
theorem height_one_disk_disjoint :
    Disjoint (Metric.closedBall ((3/2 : ℂ)+Complex.I) (1/1000)) (rootClosure 1) := by
  have he := checked_disk_disjoint_rootClosure (by omega : 1 ≤ (1 : ℕ))
    (by norm_num : (0 : ℚ) ≤ 2) (by norm_num : (0 : ℚ) ≤ 1/1000)
    (by norm_num : (1 : ℚ) < 3/2) (by norm_num [sqNorm] : ((3/2 : ℚ)+1/1000)^2 < sqNorm (3/2,1))
    (by norm_num : ((1 : ℕ) : ℚ) ≤ 2*((3/2 : ℚ)-1)) height_one_disk_check
  simpa [embed] using he

end ArithmeticTopology.RationalBallEscape

#print axioms ArithmeticTopology.RationalBallEscape.check_sound
#print axioms ArithmeticTopology.RationalBallEscape.checked_disk_disjoint_rootClosure
#print axioms ArithmeticTopology.RationalBallEscape.height_one_disk_disjoint
