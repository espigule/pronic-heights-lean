import ArithmeticTopology.BoundedUniformPrefix
import ArithmeticTopology.BoundedUniformC1
import ArithmeticTopology.BoundedUniformC3
import ArithmeticTopology.BoundedUniformC5
import ArithmeticTopology.BoundedUniformC7
import ArithmeticTopology.BoundedUniformQ22
import ArithmeticTopology.BoundedUniformQ23

noncomputable section
namespace ArithmeticTopology.BoundedResidueGuards
open BoundedUniformPrefix BoundedUniformModel BoundedUniformGuards

theorem residue_bounds (q : ℤ) : 1/8≤residue q ∧ residue q≤7/8 := by
  rcases residue_cases q with h|h|h|h <;> rw [h] <;> norm_num

theorem residue_floor (q : ℤ) :
    residue q=3*(q:ℝ)/4+5/8-Int.floor (3*(q:ℝ)/4+5/8) := by
  have hr0 : (0:ℝ)≤(((6*q+5)%8:ℤ):ℝ) := by exact_mod_cast (Int.emod_nonneg (6*q+5) (by norm_num : (8:ℤ)≠0))
  have hr1 : (((6*q+5)%8:ℤ):ℝ)<8 := by exact_mod_cast (Int.emod_lt_of_pos (6*q+5) (by norm_num : (0:ℤ)<8))
  have hi : (8:ℝ)*(((6*q+5)/8:ℤ):ℝ)+(((6*q+5)%8:ℤ):ℝ)=6*(q:ℝ)+5 := by
    exact_mod_cast (show (8:ℤ)*((6*q+5)/8)+(6*q+5)%8=6*q+5 by omega)
  have hf : Int.floor (3*(q:ℝ)/4+5/8)=(6*q+5)/8 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  rw [hf]
  dsimp [residue]
  linarith

theorem left_guards {q : ℕ} (hq : 24≤q) {w : ℝ} (hw0 : 0≤w) (hw1 : w≤residue q+1/8) :
    0<third_lower q  (residue q) (w-residue q+1/16) (w) ∧ 0<reject_third q  (residue q) (w-residue q+1/16) (w) := by
  have hqr : (24:ℝ)≤q := by exact_mod_cast hq
  rcases residue_cases q with hr|hr|hr|hr
  · rw [hr] at hw1 ⊢
    have ht0 : 0≤w/(1/4) := by positivity
    have ht1 : w/(1/4)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1/4))).mpr; linarith
    constructor
    · convert C1_8_left_third_lower (t := w/(1/4)) hqr ht0 ht1 using 2 <;> ring
    · convert C1_8_left_reject_third (t := w/(1/4)) hqr ht0 ht1 using 2 <;> ring
  · rw [hr] at hw1 ⊢
    have ht0 : 0≤w/(1/2) := by positivity
    have ht1 : w/(1/2)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1/2))).mpr; linarith
    constructor
    · convert C3_8_left_third_lower (t := w/(1/2)) hqr ht0 ht1 using 2 <;> ring
    · convert C3_8_left_reject_third (t := w/(1/2)) hqr ht0 ht1 using 2 <;> ring
  · rw [hr] at hw1 ⊢
    have ht0 : 0≤w/(3/4) := by positivity
    have ht1 : w/(3/4)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(3/4))).mpr; linarith
    constructor
    · convert C5_8_left_third_lower (t := w/(3/4)) hqr ht0 ht1 using 2 <;> ring
    · convert C5_8_left_reject_third (t := w/(3/4)) hqr ht0 ht1 using 2 <;> ring
  · rw [hr] at hw1 ⊢
    have ht0 : 0≤w/(1) := by positivity
    have ht1 : w/(1)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1))).mpr; linarith
    constructor
    · convert C7_8_left_third_lower (t := w/(1)) hqr ht0 ht1 using 2 <;> ring
    · convert C7_8_left_reject_third (t := w/(1)) hqr ht0 ht1 using 2 <;> ring

theorem top_guards {q : ℕ} (hq : 24≤q) {v : ℝ} (hv0 : 3/16≤v) (hv1 : v≤17/16) :
    0<third_lower q  (residue q) (v) (residue q+1/8) ∧ 0<reject_third q  (residue q) (v) (residue q+1/8) := by
  have hqr : (24:ℝ)≤q := by exact_mod_cast hq
  rcases residue_cases q with hr|hr|hr|hr
  · rw [hr]
    have ht0 : 0≤(v-3/16)/(14/16) := by apply div_nonneg; linarith; norm_num
    have ht1 : (v-3/16)/(14/16)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<14/16)).mpr; linarith
    constructor
    · convert C1_8_top_third_lower (t := (v-3/16)/(14/16)) hqr ht0 ht1 using 2 <;> ring
    · convert C1_8_top_reject_third (t := (v-3/16)/(14/16)) hqr ht0 ht1 using 2 <;> ring
  · rw [hr]
    have ht0 : 0≤(v-3/16)/(14/16) := by apply div_nonneg; linarith; norm_num
    have ht1 : (v-3/16)/(14/16)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<14/16)).mpr; linarith
    constructor
    · convert C3_8_top_third_lower (t := (v-3/16)/(14/16)) hqr ht0 ht1 using 2 <;> ring
    · convert C3_8_top_reject_third (t := (v-3/16)/(14/16)) hqr ht0 ht1 using 2 <;> ring
  · rw [hr]
    have ht0 : 0≤(v-3/16)/(14/16) := by apply div_nonneg; linarith; norm_num
    have ht1 : (v-3/16)/(14/16)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<14/16)).mpr; linarith
    constructor
    · convert C5_8_top_third_lower (t := (v-3/16)/(14/16)) hqr ht0 ht1 using 2 <;> ring
    · convert C5_8_top_reject_third (t := (v-3/16)/(14/16)) hqr ht0 ht1 using 2 <;> ring
  · rw [hr]
    have ht0 : 0≤(v-3/16)/(14/16) := by apply div_nonneg; linarith; norm_num
    have ht1 : (v-3/16)/(14/16)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<14/16)).mpr; linarith
    constructor
    · convert C7_8_top_third_lower (t := (v-3/16)/(14/16)) hqr ht0 ht1 using 2 <;> ring
    · convert C7_8_top_reject_third (t := (v-3/16)/(14/16)) hqr ht0 ht1 using 2 <;> ring

theorem right_guards {q : ℕ} (hq : 24≤q) {w : ℝ} (hw0 : 0≤w) (hw1 : w≤residue q+1/8) :
    0<reject_second_vertical q  (17/16) (w) := by
  have hqr : (24:ℝ)≤q := by exact_mod_cast hq
  rcases residue_cases q with hr|hr|hr|hr
  · rw [hr] at hw1
    have ht0 : 0≤w/(1/4) := by positivity
    have ht1 : w/(1/4)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1/4))).mpr; linarith
    convert C1_8_right_reject_second_vertical (t := w/(1/4)) hqr ht0 ht1 using 2; ring
  · rw [hr] at hw1
    have ht0 : 0≤w/(1/2) := by positivity
    have ht1 : w/(1/2)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1/2))).mpr; linarith
    convert C3_8_right_reject_second_vertical (t := w/(1/2)) hqr ht0 ht1 using 2; ring
  · rw [hr] at hw1
    have ht0 : 0≤w/(3/4) := by positivity
    have ht1 : w/(3/4)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(3/4))).mpr; linarith
    convert C5_8_right_reject_second_vertical (t := w/(3/4)) hqr ht0 ht1 using 2; ring
  · rw [hr] at hw1
    have ht0 : 0≤w/(1) := by positivity
    have ht1 : w/(1)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1))).mpr; linarith
    convert C7_8_right_reject_second_vertical (t := w/(1)) hqr ht0 ht1 using 2; ring

theorem fixed_left_guards {q : ℕ} (hq0 : 22≤q) (hq1 : q≤23) {w : ℝ} (hw0 : 0≤w) (hw1 : w≤residue q+1/8) :
    0<first_lower q  (w-residue q+1/16) (w) ∧ 0<reject_first_larger q  (w-residue q+1/16) (w) ∧ 0<second_lower q  (w-residue q+1/16) (w) ∧ 0<reject_second_larger q  (w-residue q+1/16) (w) ∧ 0<third_lower q  (residue q) (w-residue q+1/16) (w) ∧ 0<reject_third q  (residue q) (w-residue q+1/16) (w) := by
  rcases (show q=22 ∨ q=23 by omega) with hq|hq
  · subst q
    norm_num [residue] at hw1 ⊢
    have ht0 : 0≤w/(1/4) := by positivity
    have ht1 : w/(1/4)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1/4))).mpr; linarith
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · convert fixed22_left_first_lower (t := w/(1/4)) ht0 ht1 using 2 <;> ring
    · convert fixed22_left_reject_first_larger (t := w/(1/4)) ht0 ht1 using 2 <;> ring
    · convert fixed22_left_second_lower (t := w/(1/4)) ht0 ht1 using 2 <;> ring
    · convert fixed22_left_reject_second_larger (t := w/(1/4)) ht0 ht1 using 2 <;> ring
    · convert fixed22_left_third_lower (t := w/(1/4)) ht0 ht1 using 2 <;> ring
    · convert fixed22_left_reject_third (t := w/(1/4)) ht0 ht1 using 2 <;> ring
  · subst q
    norm_num [residue] at hw1 ⊢
    have ht0 : 0≤w/(1) := by positivity
    have ht1 : w/(1)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1))).mpr; linarith
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · convert fixed23_left_first_lower (t := w/(1)) ht0 ht1 using 2 <;> ring
    · convert fixed23_left_reject_first_larger (t := w/(1)) ht0 ht1 using 2 <;> ring
    · convert fixed23_left_second_lower (t := w/(1)) ht0 ht1 using 2 <;> ring
    · convert fixed23_left_reject_second_larger (t := w/(1)) ht0 ht1 using 2 <;> ring
    · convert fixed23_left_third_lower (t := w/(1)) ht0 ht1 using 2 <;> ring
    · convert fixed23_left_reject_third (t := w/(1)) ht0 ht1 using 2 <;> ring

theorem fixed_top_guards {q : ℕ} (hq0 : 22≤q) (hq1 : q≤23) {v : ℝ} (hv0 : 3/16≤v) (hv1 : v≤17/16) :
    0<first_lower q  (v) (residue q+1/8) ∧ 0<reject_first_larger q  (v) (residue q+1/8) ∧ 0<second_lower q  (v) (residue q+1/8) ∧ 0<reject_second_larger q  (v) (residue q+1/8) ∧ 0<third_lower q  (residue q) (v) (residue q+1/8) ∧ 0<reject_third q  (residue q) (v) (residue q+1/8) := by
  rcases (show q=22 ∨ q=23 by omega) with hq|hq
  · subst q
    norm_num [residue] 
    have ht0 : 0≤(v-3/16)/(14/16) := by apply div_nonneg; linarith; norm_num
    have ht1 : (v-3/16)/(14/16)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<14/16)).mpr; linarith
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · convert fixed22_top_first_lower (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed22_top_reject_first_larger (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed22_top_second_lower (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed22_top_reject_second_larger (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed22_top_third_lower (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed22_top_reject_third (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
  · subst q
    norm_num [residue] 
    have ht0 : 0≤(v-3/16)/(14/16) := by apply div_nonneg; linarith; norm_num
    have ht1 : (v-3/16)/(14/16)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<14/16)).mpr; linarith
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · convert fixed23_top_first_lower (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed23_top_reject_first_larger (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed23_top_second_lower (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed23_top_reject_second_larger (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed23_top_third_lower (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring
    · convert fixed23_top_reject_third (t := (v-3/16)/(14/16)) ht0 ht1 using 2; ring

theorem fixed_right_guards {q : ℕ} (hq0 : 22≤q) (hq1 : q≤23) {w : ℝ} (hw0 : 0≤w) (hw1 : w≤residue q+1/8) :
    0<first_lower q  (17/16) (w) ∧ 0<reject_first_larger q  (17/16) (w) ∧ 0<second_lower q  (17/16) (w) ∧ 0<reject_second_larger q  (17/16) (w) ∧ 0<reject_second_vertical q  (17/16) (w) := by
  rcases (show q=22 ∨ q=23 by omega) with hq|hq
  · subst q
    norm_num [residue] at hw1 ⊢
    have ht0 : 0≤w/(1/4) := by positivity
    have ht1 : w/(1/4)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1/4))).mpr; linarith
    refine ⟨?_,?_,?_,?_,?_⟩
    · convert fixed22_right_first_lower (t := w/(1/4)) ht0 ht1 using 2; ring
    · convert fixed22_right_reject_first_larger (t := w/(1/4)) ht0 ht1 using 2; ring
    · convert fixed22_right_second_lower (t := w/(1/4)) ht0 ht1 using 2; ring
    · convert fixed22_right_reject_second_larger (t := w/(1/4)) ht0 ht1 using 2; ring
    · convert fixed22_right_reject_second_vertical (t := w/(1/4)) ht0 ht1 using 2; ring
  · subst q
    norm_num [residue] at hw1 ⊢
    have ht0 : 0≤w/(1) := by positivity
    have ht1 : w/(1)≤1 := by apply (div_le_one (by norm_num : (0:ℝ)<(1))).mpr; linarith
    refine ⟨?_,?_,?_,?_,?_⟩
    · convert fixed23_right_first_lower (t := w/(1)) ht0 ht1 using 2; ring
    · convert fixed23_right_reject_first_larger (t := w/(1)) ht0 ht1 using 2; ring
    · convert fixed23_right_second_lower (t := w/(1)) ht0 ht1 using 2; ring
    · convert fixed23_right_reject_second_larger (t := w/(1)) ht0 ht1 using 2; ring
    · convert fixed23_right_reject_second_vertical (t := w/(1)) ht0 ht1 using 2; ring

end ArithmeticTopology.BoundedResidueGuards
