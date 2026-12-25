import ArithmeticTopology.Classification
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact counting of positive pronic heights, independently of the geometric classification. -/
noncomputable section
open Finset
namespace ArithmeticTopology.PronicCounting

def cutoff (H : ℕ) : ℕ := ⌊(1 + Real.sqrt (4 * (H:ℝ) + 1))/2⌋₊
def heights (H : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 H).filter (fun h => ∃ q : ℕ, 2 ≤ q ∧ h = q*(q-1))

private theorem real_pronic_iff {q H : ℕ} (hq : 1 ≤ q) :
    q*(q-1) ≤ H ↔ (q:ℝ) ≤ (1 + Real.sqrt (4*(H:ℝ)+1))/2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 4*(H:ℝ)+1 by positivity)
  have hs0 := Real.sqrt_nonneg (4*(H:ℝ)+1)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have he : ((q*(q-1):ℕ):ℝ) = (q:ℝ)*((q:ℝ)-1) := by
    rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
  rw [← Nat.cast_le (α:=ℝ), he]
  constructor <;> intro h
  · nlinarith [sq_nonneg (Real.sqrt (4*(H:ℝ)+1) - (2*(q:ℝ)-1))]
  · nlinarith [sq_nonneg (Real.sqrt (4*(H:ℝ)+1) + (2*(q:ℝ)-1))]

theorem pronic_le_iff {q H : ℕ} (hq : 1 ≤ q) :
    q*(q-1) ≤ H ↔ q ≤ cutoff H := by
  rw [real_pronic_iff hq, cutoff, Nat.le_floor_iff (by positivity)]

private theorem pronic_injective : Set.InjOn (fun q : ℕ => q*(q-1)) (Set.Ici 2) := by
  intro q hq r hr he
  have hq1 : 1 ≤ q := by exact le_trans (by norm_num) hq
  have hr1 : 1 ≤ r := by exact le_trans (by norm_num) hr
  have hqsub : q-1+1=q := Nat.sub_add_cancel hq1
  have hrsub : r-1+1=r := Nat.sub_add_cancel hr1
  nlinarith

theorem heights_eq_image (H : ℕ) :
    heights H = (Icc 2 (cutoff H)).image (fun q : ℕ => q*(q-1)) := by
  ext h
  simp only [heights,mem_filter,mem_Icc,mem_image]
  constructor
  · rintro ⟨⟨_,hu⟩,q,hq,rfl⟩
    exact ⟨q,⟨hq,(pronic_le_iff (by omega)).mp hu⟩,rfl⟩
  · rintro ⟨q,⟨hq,hb⟩,rfl⟩
    refine ⟨⟨?_,(pronic_le_iff (by omega)).mpr hb⟩,q,hq,rfl⟩
    have hp : 1 ≤ q-1 := by omega
    nlinarith

theorem count_formula (H : ℕ) :
    (heights H).card = cutoff H - 1 := by
  rw [heights_eq_image,Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro q hq r hr he
    exact pronic_injective (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hr).1 he

theorem cutoff_pos (H : ℕ) : 1 ≤ cutoff H := by
  apply Nat.le_floor
  have hs := Real.sq_sqrt (show 0 ≤ 4*(H:ℝ)+1 by positivity)
  have hs0 := Real.sqrt_nonneg (4*(H:ℝ)+1)
  norm_num only [Nat.cast_one]
  nlinarith

theorem count_error_bound (H : ℕ) :
    |((heights H).card : ℝ) - Real.sqrt H| ≤ 2 := by
  have hc := cutoff_pos H
  have hl := Nat.floor_le (show 0 ≤ (1+Real.sqrt (4*(H:ℝ)+1))/2 by positivity)
  have hu := Nat.lt_floor_add_one ((1+Real.sqrt (4*(H:ℝ)+1))/2)
  have hs := Real.sq_sqrt (show 0 ≤ 4*(H:ℝ)+1 by positivity)
  have hs0 := Real.sqrt_nonneg (4*(H:ℝ)+1)
  have ht := Real.sq_sqrt (show 0 ≤ (H:ℝ) by positivity)
  have ht0 := Real.sqrt_nonneg (H:ℝ)
  change (cutoff H:ℝ) ≤ _ at hl
  change _ < (cutoff H:ℝ)+1 at hu
  have hb : 2*Real.sqrt H ≤ Real.sqrt (4*(H:ℝ)+1) := by nlinarith
  have hb' : Real.sqrt (4*(H:ℝ)+1) ≤ 2*Real.sqrt H+1 := by nlinarith
  rw [count_formula,Nat.cast_sub hc,Nat.cast_one,abs_le]
  constructor <;> linarith

end ArithmeticTopology.PronicCounting
#print axioms ArithmeticTopology.PronicCounting.pronic_le_iff
#print axioms ArithmeticTopology.PronicCounting.heights_eq_image
#print axioms ArithmeticTopology.PronicCounting.count_formula
#print axioms ArithmeticTopology.PronicCounting.cutoff_pos
#print axioms ArithmeticTopology.PronicCounting.count_error_bound
