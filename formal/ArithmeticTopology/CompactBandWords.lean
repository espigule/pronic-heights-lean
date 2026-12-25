import ArithmeticTopology.ConeWords

noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace ArithmeticTopology.CompactBandWords
open CentralWords TerminalRenewal TerminalWedge ConeWords
def denominator (x : ℝ) : ℝ := x^5*(x-1)^2
def margin : ℝ := 1/10000000
def HasReturn (x u w : ℝ) : Prop :=
  ∃ b : Bool, ∃ ds : List ℤ, Admissible ds ∧ 0 < ds.length ∧ ds.length ≤ 5 ∧
    rectangle x (run x (source x b u w) ds)
theorem denominator_pos {x : ℝ} (hx : 1 < x) : 0 < denominator x := by
  unfold denominator
  have : 0 < x := by linarith
  have : 0 < x-1 := by linarith
  positivity

def line_0_0 (x : ℝ) : ℝ := (((20000001:ℝ)/10000000)*x^4 + ((-15000001:ℝ)/5000000)*x^5 + ((10000001:ℝ)/10000000)*x^6) / denominator x
def line_0_1 (x : ℝ) : ℝ := (((-40000001:ℝ)/10000000)*x^4 + ((15000001:ℝ)/5000000)*x^5 + ((9999999:ℝ)/10000000)*x^6) / denominator x
def line_0_2 (x : ℝ) : ℝ := (((-29999999:ℝ)/10000000)*x^4 + ((-10000001:ℝ)/5000000)*x^5 + ((10000001:ℝ)/10000000)*x^6) / denominator x
def line_0_3 (x : ℝ) : ℝ := (((9999999:ℝ)/10000000)*x^4 + ((-9999999:ℝ)/5000000)*x^5 + ((9999999:ℝ)/10000000)*x^6) / denominator x
def region_0 (x u w : ℝ) : Prop :=
  line_0_0 x ≤ u ∧ line_0_2 x ≤ 1*u+w ∧ u ≤ line_0_1 x ∧ 1*u+w ≤ line_0_3 x
theorem return_0 {x u w : ℝ} (hx : 1 < x) (h : region_0 x u w) : HasReturn x u w := by
  refine ⟨false,([-1] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^1 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^1*(u-line_0_0 x) = (run x (source x false u w) [-1]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_0_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^1*(line_0_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_0_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^1*(1*u+w-line_0_2 x) = (run x (source x false u w) [-1]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_0_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^1*(line_0_3 x-(1*u+w)) = radiusV x-margin-(run x (source x false u w) [-1]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_0_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_3_0 (x : ℝ) : ℝ := (((-29999999:ℝ)/10000000)*x^3 + ((39999999:ℝ)/5000000)*x^4 + ((-59999999:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_3_1 (x : ℝ) : ℝ := (((-90000001:ℝ)/10000000)*x^3 + ((70000001:ℝ)/5000000)*x^4 + ((-60000001:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_3_2 (x : ℝ) : ℝ := (((-79999999:ℝ)/10000000)*x^3 + ((49999999:ℝ)/5000000)*x^4 + ((-79999999:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def line_3_3 (x : ℝ) : ℝ := (((-40000001:ℝ)/10000000)*x^3 + ((50000001:ℝ)/5000000)*x^4 + ((-80000001:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def region_3 (x u w : ℝ) : Prop :=
  line_3_0 x ≤ u ∧ line_3_2 x ≤ 2*u+w ∧ u ≤ line_3_1 x ∧ 2*u+w ≤ line_3_3 x
theorem return_3 {x u w : ℝ} (hx : 1 < x) (h : region_3 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -6] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^2 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^2*(u-line_3_0 x) = (run x (source x false u w) [-1, -6]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_3_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^2*(line_3_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -6]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_3_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^2*(2*u+w-line_3_2 x) = (run x (source x false u w) [-1, -6]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_3_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^2*(line_3_3 x-(2*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -6]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_3_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_4_0 (x : ℝ) : ℝ := (((-19999999:ℝ)/10000000)*x^3 + ((29999999:ℝ)/5000000)*x^4 + ((-49999999:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_4_1 (x : ℝ) : ℝ := (((-80000001:ℝ)/10000000)*x^3 + ((60000001:ℝ)/5000000)*x^4 + ((-50000001:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_4_2 (x : ℝ) : ℝ := (((-69999999:ℝ)/10000000)*x^3 + ((39999999:ℝ)/5000000)*x^4 + ((-69999999:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def line_4_3 (x : ℝ) : ℝ := (((-30000001:ℝ)/10000000)*x^3 + ((40000001:ℝ)/5000000)*x^4 + ((-70000001:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def region_4 (x u w : ℝ) : Prop :=
  line_4_0 x ≤ u ∧ line_4_2 x ≤ 2*u+w ∧ u ≤ line_4_1 x ∧ 2*u+w ≤ line_4_3 x
theorem return_4 {x u w : ℝ} (hx : 1 < x) (h : region_4 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -5] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^2 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^2*(u-line_4_0 x) = (run x (source x false u w) [-1, -5]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_4_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^2*(line_4_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -5]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_4_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^2*(2*u+w-line_4_2 x) = (run x (source x false u w) [-1, -5]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_4_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^2*(line_4_3 x-(2*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -5]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_4_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_5_0 (x : ℝ) : ℝ := (((-9999999:ℝ)/10000000)*x^3 + ((19999999:ℝ)/5000000)*x^4 + ((-39999999:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_5_1 (x : ℝ) : ℝ := (((-70000001:ℝ)/10000000)*x^3 + ((50000001:ℝ)/5000000)*x^4 + ((-40000001:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_5_2 (x : ℝ) : ℝ := (((-59999999:ℝ)/10000000)*x^3 + ((29999999:ℝ)/5000000)*x^4 + ((-59999999:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def line_5_3 (x : ℝ) : ℝ := (((-20000001:ℝ)/10000000)*x^3 + ((30000001:ℝ)/5000000)*x^4 + ((-60000001:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def region_5 (x u w : ℝ) : Prop :=
  line_5_0 x ≤ u ∧ line_5_2 x ≤ 2*u+w ∧ u ≤ line_5_1 x ∧ 2*u+w ≤ line_5_3 x
theorem return_5 {x u w : ℝ} (hx : 1 < x) (h : region_5 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -4] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^2 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^2*(u-line_5_0 x) = (run x (source x false u w) [-1, -4]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_5_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^2*(line_5_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -4]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_5_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^2*(2*u+w-line_5_2 x) = (run x (source x false u w) [-1, -4]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_5_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^2*(line_5_3 x-(2*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -4]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_5_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_6_0 (x : ℝ) : ℝ := (((1:ℝ)/10000000)*x^3 + ((9999999:ℝ)/5000000)*x^4 + ((-29999999:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_6_1 (x : ℝ) : ℝ := (((-60000001:ℝ)/10000000)*x^3 + ((40000001:ℝ)/5000000)*x^4 + ((-30000001:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_6_2 (x : ℝ) : ℝ := (((-49999999:ℝ)/10000000)*x^3 + ((19999999:ℝ)/5000000)*x^4 + ((-49999999:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def line_6_3 (x : ℝ) : ℝ := (((-10000001:ℝ)/10000000)*x^3 + ((20000001:ℝ)/5000000)*x^4 + ((-50000001:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def region_6 (x u w : ℝ) : Prop :=
  line_6_0 x ≤ u ∧ line_6_2 x ≤ 2*u+w ∧ u ≤ line_6_1 x ∧ 2*u+w ≤ line_6_3 x
theorem return_6 {x u w : ℝ} (hx : 1 < x) (h : region_6 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -3] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^2 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^2*(u-line_6_0 x) = (run x (source x false u w) [-1, -3]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_6_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^2*(line_6_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -3]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_6_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^2*(2*u+w-line_6_2 x) = (run x (source x false u w) [-1, -3]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_6_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^2*(line_6_3 x-(2*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -3]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_6_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_7_0 (x : ℝ) : ℝ := (((10000001:ℝ)/10000000)*x^3 + ((-1:ℝ)/5000000)*x^4 + ((-19999999:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_7_1 (x : ℝ) : ℝ := (((-50000001:ℝ)/10000000)*x^3 + ((30000001:ℝ)/5000000)*x^4 + ((-20000001:ℝ)/10000000)*x^5 + (1:ℝ)*x^6) / denominator x
def line_7_2 (x : ℝ) : ℝ := (((-39999999:ℝ)/10000000)*x^3 + ((9999999:ℝ)/5000000)*x^4 + ((-39999999:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def line_7_3 (x : ℝ) : ℝ := (((-1:ℝ)/10000000)*x^3 + ((10000001:ℝ)/5000000)*x^4 + ((-40000001:ℝ)/10000000)*x^5 + (2:ℝ)*x^6) / denominator x
def region_7 (x u w : ℝ) : Prop :=
  line_7_0 x ≤ u ∧ line_7_2 x ≤ 2*u+w ∧ u ≤ line_7_1 x ∧ 2*u+w ≤ line_7_3 x
theorem return_7 {x u w : ℝ} (hx : 1 < x) (h : region_7 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -2] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^2 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^2*(u-line_7_0 x) = (run x (source x false u w) [-1, -2]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_7_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^2*(line_7_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -2]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_7_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^2*(2*u+w-line_7_2 x) = (run x (source x false u w) [-1, -2]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_7_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^2*(line_7_3 x-(2*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -2]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_7_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_8_0 (x : ℝ) : ℝ := (((30000001:ℝ)/10000000)*x^3 + ((-45000001:ℝ)/5000000)*x^4 + ((110000001:ℝ)/10000000)*x^5 + (-6:ℝ)*x^6 + (1:ℝ)*x^7) / denominator x
def line_8_1 (x : ℝ) : ℝ := (((-30000001:ℝ)/10000000)*x^3 + ((-14999999:ℝ)/5000000)*x^4 + ((109999999:ℝ)/10000000)*x^5 + (-6:ℝ)*x^6 + (1:ℝ)*x^7) / denominator x
def line_8_2 (x : ℝ) : ℝ := (((-19999999:ℝ)/10000000)*x^3 + ((-60000001:ℝ)/5000000)*x^4 + ((210000001:ℝ)/10000000)*x^5 + (-14:ℝ)*x^6 + (3:ℝ)*x^7) / denominator x
def line_8_3 (x : ℝ) : ℝ := (((19999999:ℝ)/10000000)*x^3 + ((-59999999:ℝ)/5000000)*x^4 + ((209999999:ℝ)/10000000)*x^5 + (-14:ℝ)*x^6 + (3:ℝ)*x^7) / denominator x
def region_8 (x u w : ℝ) : Prop :=
  line_8_0 x ≤ u ∧ line_8_2 x ≤ 2*u+w ∧ u ≤ line_8_1 x ∧ 2*u+w ≤ line_8_3 x
theorem return_8 {x u w : ℝ} (hx : 1 < x) (h : region_8 x u w) : HasReturn x u w := by
  refine ⟨true,([-6, 0] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^2 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^2*(u-line_8_0 x) = (run x (source x true u w) [-6, 0]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_8_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^2*(line_8_1 x-(u)) = 3/(x-1)-margin-(run x (source x true u w) [-6, 0]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_8_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^2*(2*u+w-line_8_2 x) = (run x (source x true u w) [-6, 0]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_8_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^2*(line_8_3 x-(2*u+w)) = radiusV x-margin-(run x (source x true u w) [-6, 0]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_8_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_9_0 (x : ℝ) : ℝ := (((40000001:ℝ)/10000000)*x^3 + ((-55000001:ℝ)/5000000)*x^4 + ((120000001:ℝ)/10000000)*x^5 + (-6:ℝ)*x^6 + (1:ℝ)*x^7) / denominator x
def line_9_1 (x : ℝ) : ℝ := (((-20000001:ℝ)/10000000)*x^3 + ((-24999999:ℝ)/5000000)*x^4 + ((119999999:ℝ)/10000000)*x^5 + (-6:ℝ)*x^6 + (1:ℝ)*x^7) / denominator x
def line_9_2 (x : ℝ) : ℝ := (((-9999999:ℝ)/10000000)*x^3 + ((-70000001:ℝ)/5000000)*x^4 + ((220000001:ℝ)/10000000)*x^5 + (-14:ℝ)*x^6 + (3:ℝ)*x^7) / denominator x
def line_9_3 (x : ℝ) : ℝ := (((29999999:ℝ)/10000000)*x^3 + ((-69999999:ℝ)/5000000)*x^4 + ((219999999:ℝ)/10000000)*x^5 + (-14:ℝ)*x^6 + (3:ℝ)*x^7) / denominator x
def region_9 (x u w : ℝ) : Prop :=
  line_9_0 x ≤ u ∧ line_9_2 x ≤ 2*u+w ∧ u ≤ line_9_1 x ∧ 2*u+w ≤ line_9_3 x
theorem return_9 {x u w : ℝ} (hx : 1 < x) (h : region_9 x u w) : HasReturn x u w := by
  refine ⟨true,([-6, 1] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^2 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^2*(u-line_9_0 x) = (run x (source x true u w) [-6, 1]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_9_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^2*(line_9_1 x-(u)) = 3/(x-1)-margin-(run x (source x true u w) [-6, 1]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_9_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^2*(2*u+w-line_9_2 x) = (run x (source x true u w) [-6, 1]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_9_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^2*(line_9_3 x-(2*u+w)) = radiusV x-margin-(run x (source x true u w) [-6, 1]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_9_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_12_0 (x : ℝ) : ℝ := (((-29999999:ℝ)/10000000)*x^2 + ((39999999:ℝ)/5000000)*x^3 + ((-59999999:ℝ)/10000000)*x^4 + (1:ℝ)*x^5) / denominator x
def line_12_1 (x : ℝ) : ℝ := (((-90000001:ℝ)/10000000)*x^2 + ((70000001:ℝ)/5000000)*x^3 + ((-60000001:ℝ)/10000000)*x^4 + (1:ℝ)*x^5) / denominator x
def line_12_2 (x : ℝ) : ℝ := (((-79999999:ℝ)/10000000)*x^2 + ((49999999:ℝ)/5000000)*x^3 + ((-79999999:ℝ)/10000000)*x^4 + (2:ℝ)*x^5) / denominator x
def line_12_3 (x : ℝ) : ℝ := (((-40000001:ℝ)/10000000)*x^2 + ((50000001:ℝ)/5000000)*x^3 + ((-80000001:ℝ)/10000000)*x^4 + (2:ℝ)*x^5) / denominator x
def region_12 (x u w : ℝ) : Prop :=
  line_12_0 x ≤ u ∧ line_12_2 x ≤ 3*u+w ∧ u ≤ line_12_1 x ∧ 3*u+w ≤ line_12_3 x
theorem return_12 {x u w : ℝ} (hx : 1 < x) (h : region_12 x u w) : HasReturn x u w := by
  refine ⟨false,([-2, -1, -6] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_12_0 x) = (run x (source x false u w) [-2, -1, -6]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_12_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_12_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-2, -1, -6]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_12_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_12_2 x) = (run x (source x false u w) [-2, -1, -6]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_12_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_12_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-2, -1, -6]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_12_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_13_0 (x : ℝ) : ℝ := (((-19999999:ℝ)/10000000)*x^2 + ((29999999:ℝ)/5000000)*x^3 + ((-49999999:ℝ)/10000000)*x^4 + (1:ℝ)*x^5) / denominator x
def line_13_1 (x : ℝ) : ℝ := (((-80000001:ℝ)/10000000)*x^2 + ((60000001:ℝ)/5000000)*x^3 + ((-50000001:ℝ)/10000000)*x^4 + (1:ℝ)*x^5) / denominator x
def line_13_2 (x : ℝ) : ℝ := (((-69999999:ℝ)/10000000)*x^2 + ((39999999:ℝ)/5000000)*x^3 + ((-69999999:ℝ)/10000000)*x^4 + (2:ℝ)*x^5) / denominator x
def line_13_3 (x : ℝ) : ℝ := (((-30000001:ℝ)/10000000)*x^2 + ((40000001:ℝ)/5000000)*x^3 + ((-70000001:ℝ)/10000000)*x^4 + (2:ℝ)*x^5) / denominator x
def region_13 (x u w : ℝ) : Prop :=
  line_13_0 x ≤ u ∧ line_13_2 x ≤ 3*u+w ∧ u ≤ line_13_1 x ∧ 3*u+w ≤ line_13_3 x
theorem return_13 {x u w : ℝ} (hx : 1 < x) (h : region_13 x u w) : HasReturn x u w := by
  refine ⟨false,([-2, -1, -5] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_13_0 x) = (run x (source x false u w) [-2, -1, -5]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_13_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_13_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-2, -1, -5]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_13_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_13_2 x) = (run x (source x false u w) [-2, -1, -5]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_13_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_13_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-2, -1, -5]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_13_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_14_0 (x : ℝ) : ℝ := (((-9999999:ℝ)/10000000)*x^2 + ((19999999:ℝ)/5000000)*x^3 + ((-39999999:ℝ)/10000000)*x^4 + (1:ℝ)*x^5) / denominator x
def line_14_1 (x : ℝ) : ℝ := (((-70000001:ℝ)/10000000)*x^2 + ((50000001:ℝ)/5000000)*x^3 + ((-40000001:ℝ)/10000000)*x^4 + (1:ℝ)*x^5) / denominator x
def line_14_2 (x : ℝ) : ℝ := (((-59999999:ℝ)/10000000)*x^2 + ((29999999:ℝ)/5000000)*x^3 + ((-59999999:ℝ)/10000000)*x^4 + (2:ℝ)*x^5) / denominator x
def line_14_3 (x : ℝ) : ℝ := (((-20000001:ℝ)/10000000)*x^2 + ((30000001:ℝ)/5000000)*x^3 + ((-60000001:ℝ)/10000000)*x^4 + (2:ℝ)*x^5) / denominator x
def region_14 (x u w : ℝ) : Prop :=
  line_14_0 x ≤ u ∧ line_14_2 x ≤ 3*u+w ∧ u ≤ line_14_1 x ∧ 3*u+w ≤ line_14_3 x
theorem return_14 {x u w : ℝ} (hx : 1 < x) (h : region_14 x u w) : HasReturn x u w := by
  refine ⟨false,([-2, -1, -4] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_14_0 x) = (run x (source x false u w) [-2, -1, -4]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_14_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_14_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-2, -1, -4]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_14_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_14_2 x) = (run x (source x false u w) [-2, -1, -4]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_14_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_14_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-2, -1, -4]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_14_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_17_0 (x : ℝ) : ℝ := (((-19999999:ℝ)/10000000)*x^2 + ((34999999:ℝ)/5000000)*x^3 + ((-69999999:ℝ)/10000000)*x^4 + (2:ℝ)*x^5) / denominator x
def line_17_1 (x : ℝ) : ℝ := (((-80000001:ℝ)/10000000)*x^2 + ((65000001:ℝ)/5000000)*x^3 + ((-70000001:ℝ)/10000000)*x^4 + (2:ℝ)*x^5) / denominator x
def line_17_2 (x : ℝ) : ℝ := (((-69999999:ℝ)/10000000)*x^2 + ((49999999:ℝ)/5000000)*x^3 + ((-109999999:ℝ)/10000000)*x^4 + (4:ℝ)*x^5) / denominator x
def line_17_3 (x : ℝ) : ℝ := (((-30000001:ℝ)/10000000)*x^2 + ((50000001:ℝ)/5000000)*x^3 + ((-110000001:ℝ)/10000000)*x^4 + (4:ℝ)*x^5) / denominator x
def region_17 (x u w : ℝ) : Prop :=
  line_17_0 x ≤ u ∧ line_17_2 x ≤ 3*u+w ∧ u ≤ line_17_1 x ∧ 3*u+w ≤ line_17_3 x
theorem return_17 {x u w : ℝ} (hx : 1 < x) (h : region_17 x u w) : HasReturn x u w := by
  refine ⟨false,([-2, 0, -5] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_17_0 x) = (run x (source x false u w) [-2, 0, -5]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_17_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_17_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-2, 0, -5]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_17_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_17_2 x) = (run x (source x false u w) [-2, 0, -5]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_17_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_17_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-2, 0, -5]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_17_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_18_0 (x : ℝ) : ℝ := (((30000001:ℝ)/10000000)*x^2 + ((-45000001:ℝ)/5000000)*x^3 + ((110000001:ℝ)/10000000)*x^4 + (-6:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_18_1 (x : ℝ) : ℝ := (((-30000001:ℝ)/10000000)*x^2 + ((-14999999:ℝ)/5000000)*x^3 + ((109999999:ℝ)/10000000)*x^4 + (-6:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_18_2 (x : ℝ) : ℝ := (((-19999999:ℝ)/10000000)*x^2 + ((-60000001:ℝ)/5000000)*x^3 + ((210000001:ℝ)/10000000)*x^4 + (-14:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def line_18_3 (x : ℝ) : ℝ := (((19999999:ℝ)/10000000)*x^2 + ((-59999999:ℝ)/5000000)*x^3 + ((209999999:ℝ)/10000000)*x^4 + (-14:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def region_18 (x u w : ℝ) : Prop :=
  line_18_0 x ≤ u ∧ line_18_2 x ≤ 3*u+w ∧ u ≤ line_18_1 x ∧ 3*u+w ≤ line_18_3 x
theorem return_18 {x u w : ℝ} (hx : 1 < x) (h : region_18 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -6, 0] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_18_0 x) = (run x (source x false u w) [-1, -6, 0]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_18_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_18_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -6, 0]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_18_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_18_2 x) = (run x (source x false u w) [-1, -6, 0]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_18_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_18_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -6, 0]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_18_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_19_0 (x : ℝ) : ℝ := (((70000001:ℝ)/10000000)*x^2 + ((-85000001:ℝ)/5000000)*x^3 + ((150000001:ℝ)/10000000)*x^4 + (-6:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_19_1 (x : ℝ) : ℝ := (((9999999:ℝ)/10000000)*x^2 + ((-54999999:ℝ)/5000000)*x^3 + ((149999999:ℝ)/10000000)*x^4 + (-6:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_19_2 (x : ℝ) : ℝ := (((20000001:ℝ)/10000000)*x^2 + ((-100000001:ℝ)/5000000)*x^3 + ((250000001:ℝ)/10000000)*x^4 + (-14:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def line_19_3 (x : ℝ) : ℝ := (((59999999:ℝ)/10000000)*x^2 + ((-99999999:ℝ)/5000000)*x^3 + ((249999999:ℝ)/10000000)*x^4 + (-14:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def region_19 (x u w : ℝ) : Prop :=
  line_19_0 x ≤ u ∧ line_19_2 x ≤ 3*u+w ∧ u ≤ line_19_1 x ∧ 3*u+w ≤ line_19_3 x
theorem return_19 {x u w : ℝ} (hx : 1 < x) (h : region_19 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -6, 4] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_19_0 x) = (run x (source x false u w) [-1, -6, 4]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_19_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_19_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -6, 4]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_19_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_19_2 x) = (run x (source x false u w) [-1, -6, 4]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_19_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_19_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -6, 4]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_19_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_20_0 (x : ℝ) : ℝ := (((50000001:ℝ)/10000000)*x^2 + ((-60000001:ℝ)/5000000)*x^3 + ((110000001:ℝ)/10000000)*x^4 + (-5:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_20_1 (x : ℝ) : ℝ := (((-10000001:ℝ)/10000000)*x^2 + ((-29999999:ℝ)/5000000)*x^3 + ((109999999:ℝ)/10000000)*x^4 + (-5:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_20_2 (x : ℝ) : ℝ := (((1:ℝ)/10000000)*x^2 + ((-70000001:ℝ)/5000000)*x^3 + ((190000001:ℝ)/10000000)*x^4 + (-12:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def line_20_3 (x : ℝ) : ℝ := (((39999999:ℝ)/10000000)*x^2 + ((-69999999:ℝ)/5000000)*x^3 + ((189999999:ℝ)/10000000)*x^4 + (-12:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def region_20 (x u w : ℝ) : Prop :=
  line_20_0 x ≤ u ∧ line_20_2 x ≤ 3*u+w ∧ u ≤ line_20_1 x ∧ 3*u+w ≤ line_20_3 x
theorem return_20 {x u w : ℝ} (hx : 1 < x) (h : region_20 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -5, 2] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_20_0 x) = (run x (source x false u w) [-1, -5, 2]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_20_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_20_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -5, 2]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_20_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_20_2 x) = (run x (source x false u w) [-1, -5, 2]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_20_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_20_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -5, 2]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_20_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_21_0 (x : ℝ) : ℝ := (((1:ℝ)/10000000)*x^2 + ((-5000001:ℝ)/5000000)*x^3 + ((40000001:ℝ)/10000000)*x^4 + (-4:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_21_1 (x : ℝ) : ℝ := (((-60000001:ℝ)/10000000)*x^2 + ((25000001:ℝ)/5000000)*x^3 + ((39999999:ℝ)/10000000)*x^4 + (-4:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_21_2 (x : ℝ) : ℝ := (((-49999999:ℝ)/10000000)*x^2 + ((-10000001:ℝ)/5000000)*x^3 + ((100000001:ℝ)/10000000)*x^4 + (-10:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def line_21_3 (x : ℝ) : ℝ := (((-10000001:ℝ)/10000000)*x^2 + ((-9999999:ℝ)/5000000)*x^3 + ((99999999:ℝ)/10000000)*x^4 + (-10:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def region_21 (x u w : ℝ) : Prop :=
  line_21_0 x ≤ u ∧ line_21_2 x ≤ 3*u+w ∧ u ≤ line_21_1 x ∧ 3*u+w ≤ line_21_3 x
theorem return_21 {x u w : ℝ} (hx : 1 < x) (h : region_21 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -4, -3] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_21_0 x) = (run x (source x false u w) [-1, -4, -3]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_21_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_21_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -4, -3]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_21_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_21_2 x) = (run x (source x false u w) [-1, -4, -3]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_21_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_21_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -4, -3]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_21_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_22_0 (x : ℝ) : ℝ := (((10000001:ℝ)/10000000)*x^2 + ((-5000001:ℝ)/5000000)*x^3 + ((10000001:ℝ)/10000000)*x^4 + (-2:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_22_1 (x : ℝ) : ℝ := (((-50000001:ℝ)/10000000)*x^2 + ((25000001:ℝ)/5000000)*x^3 + ((9999999:ℝ)/10000000)*x^4 + (-2:ℝ)*x^5 + (1:ℝ)*x^6) / denominator x
def line_22_2 (x : ℝ) : ℝ := (((-39999999:ℝ)/10000000)*x^2 + ((-1:ℝ)/5000000)*x^3 + ((30000001:ℝ)/10000000)*x^4 + (-6:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def line_22_3 (x : ℝ) : ℝ := (((-1:ℝ)/10000000)*x^2 + ((1:ℝ)/5000000)*x^3 + ((29999999:ℝ)/10000000)*x^4 + (-6:ℝ)*x^5 + (3:ℝ)*x^6) / denominator x
def region_22 (x u w : ℝ) : Prop :=
  line_22_0 x ≤ u ∧ line_22_2 x ≤ 3*u+w ∧ u ≤ line_22_1 x ∧ 3*u+w ≤ line_22_3 x
theorem return_22 {x u w : ℝ} (hx : 1 < x) (h : region_22 x u w) : HasReturn x u w := by
  refine ⟨false,([-1, -2, -2] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_22_0 x) = (run x (source x false u w) [-1, -2, -2]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_22_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_22_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-1, -2, -2]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_22_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_22_2 x) = (run x (source x false u w) [-1, -2, -2]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_22_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_22_3 x-(3*u+w)) = radiusV x-margin-(run x (source x false u w) [-1, -2, -2]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_22_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_23_0 (x : ℝ) : ℝ := (((90000001:ℝ)/10000000)*x^2 + ((-80000001:ℝ)/5000000)*x^3 + ((20000001:ℝ)/10000000)*x^4 + (10:ℝ)*x^5 + (-6:ℝ)*x^6 + (1:ℝ)*x^7) / denominator x
def line_23_1 (x : ℝ) : ℝ := (((29999999:ℝ)/10000000)*x^2 + ((-49999999:ℝ)/5000000)*x^3 + ((19999999:ℝ)/10000000)*x^4 + (10:ℝ)*x^5 + (-6:ℝ)*x^6 + (1:ℝ)*x^7) / denominator x
def line_23_2 (x : ℝ) : ℝ := (((40000001:ℝ)/10000000)*x^2 + ((-70000001:ℝ)/5000000)*x^3 + ((-79999999:ℝ)/10000000)*x^4 + (30:ℝ)*x^5 + (-20:ℝ)*x^6 + (4:ℝ)*x^7) / denominator x
def line_23_3 (x : ℝ) : ℝ := (((79999999:ℝ)/10000000)*x^2 + ((-69999999:ℝ)/5000000)*x^3 + ((-80000001:ℝ)/10000000)*x^4 + (30:ℝ)*x^5 + (-20:ℝ)*x^6 + (4:ℝ)*x^7) / denominator x
def region_23 (x u w : ℝ) : Prop :=
  line_23_0 x ≤ u ∧ line_23_2 x ≤ 3*u+w ∧ u ≤ line_23_1 x ∧ 3*u+w ≤ line_23_3 x
theorem return_23 {x u w : ℝ} (hx : 1 < x) (h : region_23 x u w) : HasReturn x u w := by
  refine ⟨true,([-6, -1, 6] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^3 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^3*(u-line_23_0 x) = (run x (source x true u w) [-6, -1, 6]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_23_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^3*(line_23_1 x-(u)) = 3/(x-1)-margin-(run x (source x true u w) [-6, -1, 6]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_23_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^3*(3*u+w-line_23_2 x) = (run x (source x true u w) [-6, -1, 6]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_23_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^3*(line_23_3 x-(3*u+w)) = radiusV x-margin-(run x (source x true u w) [-6, -1, 6]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_23_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

def line_28_0 (x : ℝ) : ℝ := (((-19999999:ℝ)/10000000)*x^1 + ((29999999:ℝ)/5000000)*x^2 + ((-49999999:ℝ)/10000000)*x^3 + (1:ℝ)*x^4) / denominator x
def line_28_1 (x : ℝ) : ℝ := (((-80000001:ℝ)/10000000)*x^1 + ((60000001:ℝ)/5000000)*x^2 + ((-50000001:ℝ)/10000000)*x^3 + (1:ℝ)*x^4) / denominator x
def line_28_2 (x : ℝ) : ℝ := (((-69999999:ℝ)/10000000)*x^1 + ((39999999:ℝ)/5000000)*x^2 + ((-69999999:ℝ)/10000000)*x^3 + (2:ℝ)*x^4) / denominator x
def line_28_3 (x : ℝ) : ℝ := (((-30000001:ℝ)/10000000)*x^1 + ((40000001:ℝ)/5000000)*x^2 + ((-70000001:ℝ)/10000000)*x^3 + (2:ℝ)*x^4) / denominator x
def region_28 (x u w : ℝ) : Prop :=
  line_28_0 x ≤ u ∧ line_28_2 x ≤ 4*u+w ∧ u ≤ line_28_1 x ∧ 4*u+w ≤ line_28_3 x
theorem return_28 {x u w : ℝ} (hx : 1 < x) (h : region_28 x u w) : HasReturn x u w := by
  refine ⟨false,([-2, -2, -1, -5] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hpow : 0 ≤ x^4 := by positivity
  obtain ⟨h0,h2,h1,h3⟩ := h
  have he0 : x^4*(u-line_28_0 x) = (run x (source x false u w) [-2, -2, -1, -5]).1+3/(x-1)-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_28_0,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp0 := mul_nonneg hpow (sub_nonneg.mpr h0)
  rw [he0] at hp0
  have he1 : x^4*(line_28_1 x-(u)) = 3/(x-1)-margin-(run x (source x false u w) [-2, -2, -1, -5]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_28_1,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp1 := mul_nonneg hpow (sub_nonneg.mpr h1)
  rw [he1] at hp1
  have he2 : x^4*(4*u+w-line_28_2 x) = (run x (source x false u w) [-2, -2, -1, -5]).2+radiusV x-margin := by
    dsimp [run,step,source,centerP,radiusV,margin,line_28_2,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp2 := mul_nonneg hpow (sub_nonneg.mpr h2)
  rw [he2] at hp2
  have he3 : x^4*(line_28_3 x-(4*u+w)) = radiusV x-margin-(run x (source x false u w) [-2, -2, -1, -5]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_28_3,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hp3 := mul_nonneg hpow (sub_nonneg.mpr h3)
  rw [he3] at hp3
  have hm : 0 ≤ margin := by norm_num [margin]
  constructor <;> rw [abs_le]
  · constructor <;> linarith
  · constructor <;> linarith

end ArithmeticTopology.CompactBandWords
#print axioms ArithmeticTopology.CompactBandWords.return_0
#print axioms ArithmeticTopology.CompactBandWords.return_3
#print axioms ArithmeticTopology.CompactBandWords.return_4
#print axioms ArithmeticTopology.CompactBandWords.return_5
#print axioms ArithmeticTopology.CompactBandWords.return_6
#print axioms ArithmeticTopology.CompactBandWords.return_7
#print axioms ArithmeticTopology.CompactBandWords.return_8
#print axioms ArithmeticTopology.CompactBandWords.return_9
#print axioms ArithmeticTopology.CompactBandWords.return_12
#print axioms ArithmeticTopology.CompactBandWords.return_13
#print axioms ArithmeticTopology.CompactBandWords.return_14
#print axioms ArithmeticTopology.CompactBandWords.return_17
#print axioms ArithmeticTopology.CompactBandWords.return_18
#print axioms ArithmeticTopology.CompactBandWords.return_19
#print axioms ArithmeticTopology.CompactBandWords.return_20
#print axioms ArithmeticTopology.CompactBandWords.return_21
#print axioms ArithmeticTopology.CompactBandWords.return_22
#print axioms ArithmeticTopology.CompactBandWords.return_23
#print axioms ArithmeticTopology.CompactBandWords.return_28
