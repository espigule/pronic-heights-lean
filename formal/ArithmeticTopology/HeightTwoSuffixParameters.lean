import ArithmeticTopology.HeightTwoSuffixBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace ArithmeticTopology.HeightTwoSuffixParameters
open CentralWords HeightTwoSuffixBounds
open scoped BigOperators

def eval6 (a : Fin 7→ℝ) (x : ℝ) : ℝ := ∑k, a k*x^(k:ℕ)

theorem eval6_lipschitz {a : Fin 7→ℝ} {r x : ℝ}
    (hx0 : 0≤x) (hxr : x≤r) (hr1 : r≤46/25)
    (ha : (∑k,|a k|)≤169) : |eval6 a r-eval6 a x|≤22000*(r-x) := by
  have he : eval6 a r-eval6 a x=∑k, a k*(r^(k:ℕ)-x^(k:ℕ)) := by
    dsimp [eval6]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  calc
    _ ≤ ∑k,|a k*(r^(k:ℕ)-x^(k:ℕ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑k,|a k| *(130*(r-x)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (short_power_difference hx0 hxr hr1 (by omega : (k:ℕ)≤6)) (abs_nonneg _)
    _ = (∑k,|a k|)*(130*(r-x)) := by rw [Finset.sum_mul]
    _ ≤ 169*(130*(r-x)) := mul_le_mul_of_nonneg_right ha (by nlinarith)
    _ ≤ 22000*(r-x) := by nlinarith

def word0 : List ℤ := [-1, -2, 0, -2, 0, -2]
def coeffS0 (s : ℝ×ℝ) : Fin 7→ℝ := ![4,0,8,0,12,7,7*s.1 - 6*s.2]
def coeffV0 (s : ℝ×ℝ) : Fin 7→ℝ := ![2,0,6,0,10,6,6*s.1 - 5*s.2]
theorem formula0 (x : ℝ) (s : ℝ×ℝ) :
    runSV x s word0=(eval6 (coeffS0 s) x,eval6 (coeffV0 s) x) := by
  apply Prod.ext <;> norm_num [runSV,sv,pv,run,step,word0,eval6,coeffS0,coeffV0,Fin.sum_univ_succ] <;> ring

theorem coefficients0 {s : ℝ×ℝ} (hs : |s.1|≤5) (hv : |s.2|≤5) :
    (∑k,|coeffS0 s k|)≤169 ∧ (∑k,|coeffV0 s k|)≤169 := by
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hs : |7*s.1 - 6*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  have hv : |6*s.1 - 5*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  norm_num [coeffS0,coeffV0,Fin.sum_univ_succ]
  constructor <;> linarith

def word1 : List ℤ := [-1, -2, 0, -2]
def coeffS1 (s : ℝ×ℝ) : Fin 7→ℝ := ![4,0,8,5,5*s.1 - 4*s.2,0,0]
def coeffV1 (s : ℝ×ℝ) : Fin 7→ℝ := ![2,0,6,4,4*s.1 - 3*s.2,0,0]
theorem formula1 (x : ℝ) (s : ℝ×ℝ) :
    runSV x s word1=(eval6 (coeffS1 s) x,eval6 (coeffV1 s) x) := by
  apply Prod.ext <;> norm_num [runSV,sv,pv,run,step,word1,eval6,coeffS1,coeffV1,Fin.sum_univ_succ] <;> ring

theorem coefficients1 {s : ℝ×ℝ} (hs : |s.1|≤5) (hv : |s.2|≤5) :
    (∑k,|coeffS1 s k|)≤169 ∧ (∑k,|coeffV1 s k|)≤169 := by
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hs : |5*s.1 - 4*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  have hv : |4*s.1 - 3*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  norm_num [coeffS1,coeffV1,Fin.sum_univ_succ]
  constructor <;> linarith

def word2 : List ℤ := [-1, -2]
def coeffS2 (s : ℝ×ℝ) : Fin 7→ℝ := ![4,3,3*s.1 - 2*s.2,0,0,0,0]
def coeffV2 (s : ℝ×ℝ) : Fin 7→ℝ := ![2,2,2*s.1 - s.2,0,0,0,0]
theorem formula2 (x : ℝ) (s : ℝ×ℝ) :
    runSV x s word2=(eval6 (coeffS2 s) x,eval6 (coeffV2 s) x) := by
  apply Prod.ext <;> norm_num [runSV,sv,pv,run,step,word2,eval6,coeffS2,coeffV2,Fin.sum_univ_succ] <;> ring

theorem coefficients2 {s : ℝ×ℝ} (hs : |s.1|≤5) (hv : |s.2|≤5) :
    (∑k,|coeffS2 s k|)≤169 ∧ (∑k,|coeffV2 s k|)≤169 := by
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hs : |3*s.1 - 2*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  have hv : |2*s.1 - s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  norm_num [coeffS2,coeffV2,Fin.sum_univ_succ]
  constructor <;> linarith

def word3 : List ℤ := [-2, 0]
def coeffS3 (s : ℝ×ℝ) : Fin 7→ℝ := ![0,6,3*s.1 - 2*s.2,0,0,0,0]
def coeffV3 (s : ℝ×ℝ) : Fin 7→ℝ := ![0,4,2*s.1 - s.2,0,0,0,0]
theorem formula3 (x : ℝ) (s : ℝ×ℝ) :
    runSV x s word3=(eval6 (coeffS3 s) x,eval6 (coeffV3 s) x) := by
  apply Prod.ext <;> norm_num [runSV,sv,pv,run,step,word3,eval6,coeffS3,coeffV3,Fin.sum_univ_succ] <;> ring

theorem coefficients3 {s : ℝ×ℝ} (hs : |s.1|≤5) (hv : |s.2|≤5) :
    (∑k,|coeffS3 s k|)≤169 ∧ (∑k,|coeffV3 s k|)≤169 := by
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hs : |3*s.1 - 2*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  have hv : |2*s.1 - s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  norm_num [coeffS3,coeffV3,Fin.sum_univ_succ]
  constructor <;> linarith

def word4 : List ℤ := [-2]
def coeffS4 (s : ℝ×ℝ) : Fin 7→ℝ := ![4,2*s.1 - s.2,0,0,0,0,0]
def coeffV4 (s : ℝ×ℝ) : Fin 7→ℝ := ![2,s.1,0,0,0,0,0]
theorem formula4 (x : ℝ) (s : ℝ×ℝ) :
    runSV x s word4=(eval6 (coeffS4 s) x,eval6 (coeffV4 s) x) := by
  apply Prod.ext <;> norm_num [runSV,sv,pv,run,step,word4,eval6,coeffS4,coeffV4,Fin.sum_univ_succ] <;> ring

theorem coefficients4 {s : ℝ×ℝ} (hs : |s.1|≤5) (hv : |s.2|≤5) :
    (∑k,|coeffS4 s k|)≤169 ∧ (∑k,|coeffV4 s k|)≤169 := by
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hs : |2*s.1 - s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  have hv : |s.1|≤65 := by rw [abs_le]; constructor <;> linarith
  norm_num [coeffS4,coeffV4,Fin.sum_univ_succ]
  constructor <;> linarith

def word5 : List ℤ := [-2, -2]
def coeffS5 (s : ℝ×ℝ) : Fin 7→ℝ := ![4,6,3*s.1 - 2*s.2,0,0,0,0]
def coeffV5 (s : ℝ×ℝ) : Fin 7→ℝ := ![2,4,2*s.1 - s.2,0,0,0,0]
theorem formula5 (x : ℝ) (s : ℝ×ℝ) :
    runSV x s word5=(eval6 (coeffS5 s) x,eval6 (coeffV5 s) x) := by
  apply Prod.ext <;> norm_num [runSV,sv,pv,run,step,word5,eval6,coeffS5,coeffV5,Fin.sum_univ_succ] <;> ring

theorem coefficients5 {s : ℝ×ℝ} (hs : |s.1|≤5) (hv : |s.2|≤5) :
    (∑k,|coeffS5 s k|)≤169 ∧ (∑k,|coeffV5 s k|)≤169 := by
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hs : |3*s.1 - 2*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  have hv : |2*s.1 - s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  norm_num [coeffS5,coeffV5,Fin.sum_univ_succ]
  constructor <;> linarith

def word6 : List ℤ := [-2, -2, 0, 2, 2, 2]
def coeffS6 (s : ℝ×ℝ) : Fin 7→ℝ := ![-4,-6,-8,0,12,14,7*s.1 - 6*s.2]
def coeffV6 (s : ℝ×ℝ) : Fin 7→ℝ := ![-2,-4,-6,0,10,12,6*s.1 - 5*s.2]
theorem formula6 (x : ℝ) (s : ℝ×ℝ) :
    runSV x s word6=(eval6 (coeffS6 s) x,eval6 (coeffV6 s) x) := by
  apply Prod.ext <;> norm_num [runSV,sv,pv,run,step,word6,eval6,coeffS6,coeffV6,Fin.sum_univ_succ] <;> ring

theorem coefficients6 {s : ℝ×ℝ} (hs : |s.1|≤5) (hv : |s.2|≤5) :
    (∑k,|coeffS6 s k|)≤169 ∧ (∑k,|coeffV6 s k|)≤169 := by
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hs : |7*s.1 - 6*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  have hv : |6*s.1 - 5*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  norm_num [coeffS6,coeffV6,Fin.sum_univ_succ]
  constructor <;> linarith

def word7 : List ℤ := [-2, -2, 0, 2, 2]
def coeffS7 (s : ℝ×ℝ) : Fin 7→ℝ := ![-4,-6,0,10,12,6*s.1 - 5*s.2,0]
def coeffV7 (s : ℝ×ℝ) : Fin 7→ℝ := ![-2,-4,0,8,10,5*s.1 - 4*s.2,0]
theorem formula7 (x : ℝ) (s : ℝ×ℝ) :
    runSV x s word7=(eval6 (coeffS7 s) x,eval6 (coeffV7 s) x) := by
  apply Prod.ext <;> norm_num [runSV,sv,pv,run,step,word7,eval6,coeffS7,coeffV7,Fin.sum_univ_succ] <;> ring

theorem coefficients7 {s : ℝ×ℝ} (hs : |s.1|≤5) (hv : |s.2|≤5) :
    (∑k,|coeffS7 s k|)≤169 ∧ (∑k,|coeffV7 s k|)≤169 := by
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hs : |6*s.1 - 5*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  have hv : |5*s.1 - 4*s.2|≤65 := by rw [abs_le]; constructor <;> linarith
  norm_num [coeffS7,coeffV7,Fin.sum_univ_succ]
  constructor <;> linarith

def suffixes : List (List ℤ) := [word0,word1,word2,word3,word4,word5,word6,word7]
theorem parameter_bound {r x : ℝ} {s : ℝ×ℝ} {ds : List ℤ}
    (hx0 : 0≤x) (hxr : x≤r) (hr1 : r≤46/25)
    (hs : |s.1|≤5) (hv : |s.2|≤5) (hds : ds∈suffixes) :
    |(runSV x s ds).1-(runSV r s ds).1|≤22000*(r-x) ∧
    |(runSV x s ds).2-(runSV r s ds).2|≤22000*(r-x) := by
  simp only [suffixes,List.mem_cons,List.not_mem_nil,or_false] at hds
  rcases hds with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨hcS,hcV⟩ := coefficients0 hs hv
    rw [formula0,formula0]
    dsimp only
    constructor
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcS
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcV
  · obtain ⟨hcS,hcV⟩ := coefficients1 hs hv
    rw [formula1,formula1]
    dsimp only
    constructor
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcS
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcV
  · obtain ⟨hcS,hcV⟩ := coefficients2 hs hv
    rw [formula2,formula2]
    dsimp only
    constructor
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcS
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcV
  · obtain ⟨hcS,hcV⟩ := coefficients3 hs hv
    rw [formula3,formula3]
    dsimp only
    constructor
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcS
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcV
  · obtain ⟨hcS,hcV⟩ := coefficients4 hs hv
    rw [formula4,formula4]
    dsimp only
    constructor
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcS
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcV
  · obtain ⟨hcS,hcV⟩ := coefficients5 hs hv
    rw [formula5,formula5]
    dsimp only
    constructor
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcS
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcV
  · obtain ⟨hcS,hcV⟩ := coefficients6 hs hv
    rw [formula6,formula6]
    dsimp only
    constructor
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcS
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcV
  · obtain ⟨hcS,hcV⟩ := coefficients7 hs hv
    rw [formula7,formula7]
    dsimp only
    constructor
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcS
    · rw [abs_sub_comm]; exact eval6_lipschitz hx0 hxr hr1 hcV

end ArithmeticTopology.HeightTwoSuffixParameters
