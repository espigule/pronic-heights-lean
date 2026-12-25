import ArithmeticTopology.ConeWords
import ArithmeticTopology.ConePolynomials
import ArithmeticTopology.IntervalChains
import Mathlib.Tactic.FinCases

/-! Moving-strip coverage by actual compact-cone digit words. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ArithmeticTopology.ConeCover
open CentralWords TerminalRenewal TerminalWedge TerminalBounds ConeWords IntervalChains

def cut_0 (x : ℝ) : ℝ := ((8100:ℝ) + (-16200:ℝ)*(3-x)^1 + (12825:ℝ)*(3-x)^2 + (-5025:ℝ)*(3-x)^3 + (975:ℝ)*(3-x)^4 + (-75:ℝ)*(3-x)^5) / denominator x
def cut_1 (x : ℝ) : ℝ := ((8400:ℝ) + (-16772:ℝ)*(3-x)^1 + (8372:ℝ)*(3-x)^2 + (-1393:ℝ)*(3-x)^3) / denominator x
def cut_2 (x : ℝ) : ℝ := ((8400:ℝ) + (-12621:ℝ)*(3-x)^1 + (6321:ℝ)*(3-x)^2 + ((-4221:ℝ)/4)*(3-x)^3) / denominator x
def cut_3 (x : ℝ) : ℝ := ((8400:ℝ) + (58464:ℝ)*(3-x)^1 + (-70980:ℝ)*(3-x)^2 + (29232:ℝ)*(3-x)^3 + (-4179:ℝ)*(3-x)^4) / denominator x
def cut_4 (x : ℝ) : ℝ := ((10500:ℝ) + (-31521:ℝ)*(3-x)^1 + (29946:ℝ)*(3-x)^2 + ((-46221:ℝ)/4)*(3-x)^3 + (1575:ℝ)*(3-x)^4) / denominator x
def cut_5 (x : ℝ) : ℝ := ((11200:ℝ) + (-41972:ℝ)*(3-x)^1 + (39872:ℝ)*(3-x)^2 + (-15393:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def cut_6 (x : ℝ) : ℝ := ((12600:ℝ) + (-54474:ℝ)*(3-x)^1 + (48132:ℝ)*(3-x)^2 + ((-33453:ℝ)/2)*(3-x)^3 + ((4179:ℝ)/2)*(3-x)^4) / denominator x
def cut_7 (x : ℝ) : ℝ := ((16800:ℝ) + (-39284:ℝ)*(3-x)^1 + (32312:ℝ)*(3-x)^2 + (-11249:ℝ)*(3-x)^3 + (1407:ℝ)*(3-x)^4) / denominator x
def cut_8 (x : ℝ) : ℝ := ((22400:ℝ) + (-53172:ℝ)*(3-x)^1 + (42672:ℝ)*(3-x)^2 + (-15393:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def cut_9 (x : ℝ) : ℝ := ((22400:ℝ) + (-36372:ℝ)*(3-x)^1 + (17472:ℝ)*(3-x)^2 + (-2793:ℝ)*(3-x)^3) / denominator x
def cut_10 (x : ℝ) : ℝ := ((25200:ℝ) + (-71274:ℝ)*(3-x)^1 + (55482:ℝ)*(3-x)^2 + ((-35553:ℝ)/2)*(3-x)^3 + ((4179:ℝ)/2)*(3-x)^4) / denominator x
def cut_11 (x : ℝ) : ℝ := ((25200:ℝ) + (-50484:ℝ)*(3-x)^1 + (37212:ℝ)*(3-x)^2 + (-11949:ℝ)*(3-x)^3 + (1407:ℝ)*(3-x)^4) / denominator x
def cut_12 (x : ℝ) : ℝ := ((33600:ℝ) + (-69972:ℝ)*(3-x)^1 + (51072:ℝ)*(3-x)^2 + (-16793:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def cut_13 (x : ℝ) : ℝ := ((33600:ℝ) + (-61684:ℝ)*(3-x)^1 + (42112:ℝ)*(3-x)^2 + (-12649:ℝ)*(3-x)^3 + (1407:ℝ)*(3-x)^4) / denominator x
def cut_14 (x : ℝ) : ℝ := ((33600:ℝ) + (-58632:ℝ)*(3-x)^1 + (41748:ℝ)*(3-x)^2 + (-14574:ℝ)*(3-x)^3 + (2079:ℝ)*(3-x)^4) / denominator x
def cut_15 (x : ℝ) : ℝ := ((36400:ℝ) + (-145572:ℝ)*(3-x)^1 + (183372:ℝ)*(3-x)^2 + (-104993:ℝ)*(3-x)^3 + (28000:ℝ)*(3-x)^4 + (-2800:ℝ)*(3-x)^5) / denominator x
def cut_16 (x : ℝ) : ℝ := ((36400:ℝ) + (-78372:ℝ)*(3-x)^1 + (57372:ℝ)*(3-x)^2 + (-18193:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def cut_17 (x : ℝ) : ℝ := ((37800:ℝ) + (-88074:ℝ)*(3-x)^1 + (62832:ℝ)*(3-x)^2 + ((-37653:ℝ)/2)*(3-x)^3 + ((4179:ℝ)/2)*(3-x)^4) / denominator x
def cut_18 (x : ℝ) : ℝ := ((37800:ℝ) + (-81648:ℝ)*(3-x)^1 + (60564:ℝ)*(3-x)^2 + (-18753:ℝ)*(3-x)^3 + (2079:ℝ)*(3-x)^4) / denominator x
def cut_19 (x : ℝ) : ℝ := ((37800:ℝ) + (-81144:ℝ)*(3-x)^1 + (59640:ℝ)*(3-x)^2 + (-18123:ℝ)*(3-x)^3 + (1890:ℝ)*(3-x)^4 + (21:ℝ)*(3-x)^5) / denominator x
def cut_20 (x : ℝ) : ℝ := ((37800:ℝ) + (-75600:ℝ)*(3-x)^1 + (59850:ℝ)*(3-x)^2 + (-23450:ℝ)*(3-x)^3 + (4550:ℝ)*(3-x)^4 + (-350:ℝ)*(3-x)^5) / denominator x
def cut_21 (x : ℝ) : ℝ := ((50400:ℝ) + (-104874:ℝ)*(3-x)^1 + (70182:ℝ)*(3-x)^2 + ((-39753:ℝ)/2)*(3-x)^3 + ((4179:ℝ)/2)*(3-x)^4) / denominator x
def cut_22 (x : ℝ) : ℝ := ((50400:ℝ) + (-92526:ℝ)*(3-x)^1 + (63168:ℝ)*(3-x)^2 + ((-37947:ℝ)/2)*(3-x)^3 + ((4221:ℝ)/2)*(3-x)^4) / denominator x
def cut_23 (x : ℝ) : ℝ := ((63000:ℝ) + (-222474:ℝ)*(3-x)^1 + (249732:ℝ)*(3-x)^2 + ((-260253:ℝ)/2)*(3-x)^3 + ((65079:ℝ)/2)*(3-x)^4 + (-3150:ℝ)*(3-x)^5) / denominator x
def cut_24 (x : ℝ) : ℝ := ((63000:ℝ) + (-115248:ℝ)*(3-x)^1 + (75264:ℝ)*(3-x)^2 + (-20853:ℝ)*(3-x)^3 + (2079:ℝ)*(3-x)^4) / denominator x
def cut_25 (x : ℝ) : ℝ := ((72800:ℝ) + (-125972:ℝ)*(3-x)^1 + (77672:ℝ)*(3-x)^2 + (-20993:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def cut_26 (x : ℝ) : ℝ := ((75600:ℝ) + (-352044:ℝ)*(3-x)^1 + (397740:ℝ)*(3-x)^2 + (-196623:ℝ)*(3-x)^3 + (45990:ℝ)*(3-x)^4 + (-4179:ℝ)*(3-x)^5) / denominator x
def cut_27 (x : ℝ) : ℝ := ((75600:ℝ) + (-151200:ℝ)*(3-x)^1 + (119700:ℝ)*(3-x)^2 + (-46900:ℝ)*(3-x)^3 + (9100:ℝ)*(3-x)^4 + (-700:ℝ)*(3-x)^5) / denominator x

def cuts (x : ℝ) (i : Fin 28) : ℝ :=
  match i.val with
  | 0 => cut_0 x
  | 1 => cut_1 x
  | 2 => cut_2 x
  | 3 => cut_3 x
  | 4 => cut_4 x
  | 5 => cut_5 x
  | 6 => cut_6 x
  | 7 => cut_7 x
  | 8 => cut_8 x
  | 9 => cut_9 x
  | 10 => cut_10 x
  | 11 => cut_11 x
  | 12 => cut_12 x
  | 13 => cut_13 x
  | 14 => cut_14 x
  | 15 => cut_15 x
  | 16 => cut_16 x
  | 17 => cut_17 x
  | 18 => cut_18 x
  | 19 => cut_19 x
  | 20 => cut_20 x
  | 21 => cut_21 x
  | 22 => cut_22 x
  | 23 => cut_23 x
  | 24 => cut_24 x
  | 25 => cut_25 x
  | 26 => cut_26 x
  | _ => cut_27 x

private theorem gap_0 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_104 x ≤ cut_0 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨1,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_0 x)-(line_104 x) = (3:ℝ)*ConePolynomials.checkPolynomial ⟨1,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_0,line_104,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_1 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_1 x ≤ line_106 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨2,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_106 x)-(cut_1 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨2,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_1,line_106,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_2 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_0 x+line_105 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨3,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_0 x+line_105 x) = (3:ℝ)*ConePolynomials.checkPolynomial ⟨3,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_0,line_105,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_3 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_1 x+line_105 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨4,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_1 x+line_105 x) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨4,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_1,line_105,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_4 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_108 x ≤ cut_0 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨5,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_0 x)-(line_108 x) = (3:ℝ)*ConePolynomials.checkPolynomial ⟨5,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_0,line_108,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_5 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_1 x ≤ line_110 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨6,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_110 x)-(cut_1 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨6,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_1,line_110,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_6 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_0 x+line_109 x ≤ (-3:ℝ)*cut_0 x+line_107 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨7,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_0 x+line_107 x)-((-3:ℝ)*cut_0 x+line_109 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨7,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_0,line_107,line_109,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_7 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_1 x+line_109 x ≤ (-3:ℝ)*cut_1 x+line_107 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨7,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_1 x+line_107 x)-((-3:ℝ)*cut_1 x+line_109 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨7,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_1,line_107,line_109,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_8 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_0 x+0 ≤ (-3:ℝ)*cut_0 x+line_111 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨8,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_0 x+line_111 x)-((1:ℝ)*cut_0 x+0) = (3:ℝ)*ConePolynomials.checkPolynomial ⟨8,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_0,line_111,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_9 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_1 x+0 ≤ (-3:ℝ)*cut_1 x+line_111 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨9,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_1 x+line_111 x)-((1:ℝ)*cut_1 x+0) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨9,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_1,line_111,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_10 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_108 x ≤ cut_1 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨10,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_1 x)-(line_108 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨10,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_1,line_108,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_11 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_2 x ≤ line_110 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨11,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_110 x)-(cut_2 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨11,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_2,line_110,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_12 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_1 x+line_109 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_1 x+line_109 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_1,line_109,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_13 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_2 x+line_109 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨9,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_2 x+line_109 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨9,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_2,line_109,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_14 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_2 x+0 ≤ (-3:ℝ)*cut_2 x+line_111 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_2 x+line_111 x)-((1:ℝ)*cut_2 x+0) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_2,line_111,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_15 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_108 x ≤ cut_2 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨14,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_2 x)-(line_108 x) = ((105:ℝ)/4)*ConePolynomials.checkPolynomial ⟨14,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_2,line_108,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_16 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_3 x ≤ line_110 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨15,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_110 x)-(cut_3 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨15,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_110,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_17 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_3 x+line_109 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨16,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_3 x+line_109 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨16,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_109,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_18 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_28 x ≤ cut_2 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨17,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_2 x)-(line_28 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨17,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_2,line_28,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_19 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_3 x ≤ line_30 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨18,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_30 x)-(cut_3 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨18,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_30,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_20 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_2 x+line_29 x ≤ (-3:ℝ)*cut_2 x+line_111 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨13,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_2 x+line_111 x)-((-2:ℝ)*cut_2 x+line_29 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨13,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_2,line_111,line_29,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_21 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_3 x+line_29 x ≤ (-3:ℝ)*cut_3 x+line_111 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_3 x+line_111 x)-((-2:ℝ)*cut_3 x+line_29 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_111,line_29,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_22 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_2 x+0 ≤ (-2:ℝ)*cut_2 x+line_31 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨19,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_2 x+line_31 x)-((1:ℝ)*cut_2 x+0) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨19,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_2,line_31,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_23 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_3 x+0 ≤ (-2:ℝ)*cut_3 x+line_31 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨20,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_3 x+line_31 x)-((1:ℝ)*cut_3 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨20,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_31,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_24 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_108 x ≤ cut_3 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨22,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_3 x)-(line_108 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨22,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_108,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_25 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_4 x ≤ line_110 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨23,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_110 x)-(cut_4 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨23,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_110,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_26 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_4 x+line_109 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨24,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_4 x+line_109 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨24,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_109,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_27 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_128 x ≤ cut_3 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨25,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_3 x)-(line_128 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨25,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_128,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_28 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_4 x ≤ line_130 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨26,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_130 x)-(cut_4 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨26,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_130,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_29 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_3 x+line_129 x ≤ (-3:ℝ)*cut_3 x+line_111 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨27,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_3 x+line_111 x)-((-3:ℝ)*cut_3 x+line_129 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨27,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_111,line_129,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_30 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_4 x+line_129 x ≤ (-3:ℝ)*cut_4 x+line_111 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨27,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_4 x+line_111 x)-((-3:ℝ)*cut_4 x+line_129 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨27,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_111,line_129,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_31 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_3 x+0 ≤ (-3:ℝ)*cut_3 x+line_131 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨21,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_3 x+line_131 x)-((1:ℝ)*cut_3 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨21,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_3,line_131,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_32 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_4 x+0 ≤ (-3:ℝ)*cut_4 x+line_131 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_4 x+line_131 x)-((1:ℝ)*cut_4 x+0) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_131,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_33 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_108 x ≤ cut_4 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨29,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_4 x)-(line_108 x) = ((105:ℝ)/4)*ConePolynomials.checkPolynomial ⟨29,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_108,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_34 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_5 x ≤ line_110 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨30,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_110 x)-(cut_5 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨30,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_110,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_35 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_5 x+line_109 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨31,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_5 x+line_109 x) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨31,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_109,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_36 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_128 x ≤ cut_4 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨32,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_4 x)-(line_128 x) = ((105:ℝ)/4)*ConePolynomials.checkPolynomial ⟨32,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_128,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_37 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_5 x ≤ line_130 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨33,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_130 x)-(cut_5 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨33,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_130,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_38 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_5 x+line_129 x ≤ (-3:ℝ)*cut_5 x+line_111 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨27,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_5 x+line_111 x)-((-3:ℝ)*cut_5 x+line_129 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨27,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_111,line_129,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_39 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_28 x ≤ cut_4 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨34,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_4 x)-(line_28 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨34,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_28,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_40 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_5 x ≤ line_30 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨35,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_30 x)-(cut_5 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨35,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_30,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_41 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_4 x+line_29 x ≤ (-3:ℝ)*cut_4 x+line_131 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨36,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_4 x+line_131 x)-((-2:ℝ)*cut_4 x+line_29 x) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨36,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_131,line_29,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_42 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_5 x+line_29 x ≤ (-3:ℝ)*cut_5 x+line_131 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨37,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_5 x+line_131 x)-((-2:ℝ)*cut_5 x+line_29 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨37,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_131,line_29,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_43 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_4 x+0 ≤ (-2:ℝ)*cut_4 x+line_31 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨38,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_4 x+line_31 x)-((1:ℝ)*cut_4 x+0) = ((21:ℝ)/4)*ConePolynomials.checkPolynomial ⟨38,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_4,line_31,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_44 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_5 x+0 ≤ (-2:ℝ)*cut_5 x+line_31 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨39,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_5 x+line_31 x)-((1:ℝ)*cut_5 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨39,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_31,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_45 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_128 x ≤ cut_5 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨41,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_5 x)-(line_128 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨41,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_128,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_46 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_6 x ≤ line_130 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨42,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_130 x)-(cut_6 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨42,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_6,line_130,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_47 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_5 x+line_129 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_5 x+line_129 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_129,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_48 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_6 x+line_129 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨40,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_6 x+line_129 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨40,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_6,line_129,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_49 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_28 x ≤ cut_5 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨43,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_5 x)-(line_28 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨43,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_5,line_28,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_50 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_6 x ≤ line_30 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨44,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_30 x)-(cut_6 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨44,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_6,line_30,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_51 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_6 x+line_29 x ≤ (-3:ℝ)*cut_6 x+line_131 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨45,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_6 x+line_131 x)-((-2:ℝ)*cut_6 x+line_29 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨45,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_6,line_131,line_29,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_52 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_6 x+0 ≤ (-2:ℝ)*cut_6 x+line_31 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨46,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_6 x+line_31 x)-((1:ℝ)*cut_6 x+0) = ((105:ℝ)/2)*ConePolynomials.checkPolynomial ⟨46,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_6,line_31,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_53 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_28 x ≤ cut_6 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨47,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_6 x)-(line_28 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨47,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_6,line_28,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_54 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_7 x ≤ line_30 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨48,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_30 x)-(cut_7 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨48,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_7,line_30,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_55 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_6 x+line_29 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_6 x+line_29 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_6,line_29,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_56 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_7 x+line_29 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨46,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_7 x+line_29 x) = (35:ℝ)*ConePolynomials.checkPolynomial ⟨46,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_7,line_29,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_57 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_7 x+0 ≤ (-2:ℝ)*cut_7 x+line_31 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_7 x+line_31 x)-((1:ℝ)*cut_7 x+0) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_7,line_31,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_58 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_28 x ≤ cut_7 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨50,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_7 x)-(line_28 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨50,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_7,line_28,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_59 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_8 x ≤ line_30 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨51,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_30 x)-(cut_8 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨51,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_30,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_60 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_8 x+line_29 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨52,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_8 x+line_29 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨52,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_29,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_61 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_32 x ≤ cut_7 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨53,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_7 x)-(line_32 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨53,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_7,line_32,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_62 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_8 x ≤ line_34 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨54,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_34 x)-(cut_8 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨54,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_34,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_63 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_7 x+line_33 x ≤ (-2:ℝ)*cut_7 x+line_31 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_7 x+line_31 x)-((-2:ℝ)*cut_7 x+line_33 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_7,line_31,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_64 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_8 x+line_33 x ≤ (-2:ℝ)*cut_8 x+line_31 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_8 x+line_31 x)-((-2:ℝ)*cut_8 x+line_33 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_31,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_65 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_7 x+0 ≤ (-2:ℝ)*cut_7 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨56,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_7 x+line_35 x)-((1:ℝ)*cut_7 x+0) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨56,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_7,line_35,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_66 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_8 x+0 ≤ (-2:ℝ)*cut_8 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨57,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_8 x+line_35 x)-((1:ℝ)*cut_8 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨57,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_35,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_67 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_144 x ≤ cut_8 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨59,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_8 x)-(line_144 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨59,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_144,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_68 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_9 x ≤ line_146 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨60,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_146 x)-(cut_9 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨60,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_146,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_69 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_8 x+line_145 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_8 x+line_145 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_145,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_70 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_9 x+line_145 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨58,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_9 x+line_145 x) = (6300:ℝ)*ConePolynomials.checkPolynomial ⟨58,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_145,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_71 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_32 x ≤ cut_8 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨61,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_8 x)-(line_32 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨61,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_32,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_72 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_9 x ≤ line_34 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨62,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_34 x)-(cut_9 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨62,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_34,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_73 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_8 x+line_33 x ≤ (-3:ℝ)*cut_8 x+line_147 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨63,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_8 x+line_147 x)-((-2:ℝ)*cut_8 x+line_33 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨63,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_8,line_147,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_74 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_9 x+line_33 x ≤ (-3:ℝ)*cut_9 x+line_147 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨64,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_9 x+line_147 x)-((-2:ℝ)*cut_9 x+line_33 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨64,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_147,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_75 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_9 x+0 ≤ (-2:ℝ)*cut_9 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨65,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_9 x+line_35 x)-((1:ℝ)*cut_9 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨65,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_35,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_76 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_120 x ≤ cut_9 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨67,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_9 x)-(line_120 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨67,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_120,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_77 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_10 x ≤ line_122 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨68,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_122 x)-(cut_10 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨68,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_10,line_122,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_78 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_9 x+line_121 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_9 x+line_121 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_121,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_79 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_10 x+line_121 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨66,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_10 x+line_121 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨66,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_10,line_121,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_80 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_32 x ≤ cut_9 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨69,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_9 x)-(line_32 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨69,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_32,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_81 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_10 x ≤ line_34 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨70,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_34 x)-(cut_10 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨70,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_10,line_34,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_82 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_9 x+line_33 x ≤ (-3:ℝ)*cut_9 x+line_123 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨71,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_9 x+line_123 x)-((-2:ℝ)*cut_9 x+line_33 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨71,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_9,line_123,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_83 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_10 x+line_33 x ≤ (-3:ℝ)*cut_10 x+line_123 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨72,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_10 x+line_123 x)-((-2:ℝ)*cut_10 x+line_33 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨72,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_10,line_123,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_84 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_10 x+0 ≤ (-2:ℝ)*cut_10 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨73,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_10 x+line_35 x)-((1:ℝ)*cut_10 x+0) = ((315:ℝ)/2)*ConePolynomials.checkPolynomial ⟨73,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_10,line_35,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_85 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_32 x ≤ cut_10 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨74,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_10 x)-(line_32 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨74,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_10,line_32,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_86 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_11 x ≤ line_34 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨75,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_34 x)-(cut_11 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨75,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_11,line_34,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_87 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_10 x+line_33 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_10 x+line_33 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_10,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_88 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_11 x+line_33 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨73,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_11 x+line_33 x) = (105:ℝ)*ConePolynomials.checkPolynomial ⟨73,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_11,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_89 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_11 x+0 ≤ (-2:ℝ)*cut_11 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_11 x+line_35 x)-((1:ℝ)*cut_11 x+0) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_11,line_35,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_90 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_32 x ≤ cut_11 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨77,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_11 x)-(line_32 x) = (84:ℝ)*ConePolynomials.checkPolynomial ⟨77,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_11,line_32,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_91 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_12 x ≤ line_34 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨78,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_34 x)-(cut_12 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨78,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_34,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_92 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_12 x+line_33 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨79,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_12 x+line_33 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨79,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_93 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_36 x ≤ cut_11 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨80,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_11 x)-(line_36 x) = (84:ℝ)*ConePolynomials.checkPolynomial ⟨80,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_11,line_36,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_94 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_12 x ≤ line_38 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨81,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_38 x)-(cut_12 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨81,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_38,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_95 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_11 x+line_37 x ≤ (-2:ℝ)*cut_11 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_11 x+line_35 x)-((-2:ℝ)*cut_11 x+line_37 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_11,line_35,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_96 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_12 x+line_37 x ≤ (-2:ℝ)*cut_12 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_12 x+line_35 x)-((-2:ℝ)*cut_12 x+line_37 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_35,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_97 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_11 x+0 ≤ (-2:ℝ)*cut_11 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨56,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_11 x+line_39 x)-((1:ℝ)*cut_11 x+0) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨56,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_11,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_98 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_12 x+0 ≤ (-2:ℝ)*cut_12 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨82,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_12 x+line_39 x)-((1:ℝ)*cut_12 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨82,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_99 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_164 x ≤ cut_12 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨83,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_12 x)-(line_164 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨83,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_164,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_100 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_13 x ≤ line_166 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨84,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_166 x)-(cut_13 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨84,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_166,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_101 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_12 x+line_165 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_12 x+line_165 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_165,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_102 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_13 x+line_165 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨82,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_13 x+line_165 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨82,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_165,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_103 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_36 x ≤ cut_12 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨85,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_12 x)-(line_36 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨85,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_36,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_104 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_13 x ≤ line_38 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨86,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_38 x)-(cut_13 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨86,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_38,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_105 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_12 x+line_37 x ≤ (-3:ℝ)*cut_12 x+line_167 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨87,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_12 x+line_167 x)-((-2:ℝ)*cut_12 x+line_37 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨87,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_12,line_167,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_106 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_13 x+line_37 x ≤ (-3:ℝ)*cut_13 x+line_167 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨88,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_13 x+line_167 x)-((-2:ℝ)*cut_13 x+line_37 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨88,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_167,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_107 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_13 x+0 ≤ (-2:ℝ)*cut_13 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_13 x+line_39 x)-((1:ℝ)*cut_13 x+0) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_108 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_164 x ≤ cut_13 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨90,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_13 x)-(line_164 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨90,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_164,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_109 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_14 x ≤ line_166 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨91,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_166 x)-(cut_14 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨91,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_166,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_110 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_14 x+line_165 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨92,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_14 x+line_165 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨92,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_165,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_111 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_36 x ≤ cut_13 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨93,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_13 x)-(line_36 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨93,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_36,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_112 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_14 x ≤ line_38 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨94,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_38 x)-(cut_14 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨94,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_38,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_113 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_14 x+line_37 x ≤ (-3:ℝ)*cut_14 x+line_167 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_14 x+line_167 x)-((-2:ℝ)*cut_14 x+line_37 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_167,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_114 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_12 x ≤ cut_13 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨95,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_13 x)-(line_12 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨95,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_12,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_115 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_14 x ≤ line_14 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨96,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_14 x)-(cut_14 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨96,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_14,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_116 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_13 x+line_13 x ≤ (-2:ℝ)*cut_13 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨97,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_13 x+line_39 x)-((-2:ℝ)*cut_13 x+line_13 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨97,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_13,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_117 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_14 x+line_13 x ≤ (-2:ℝ)*cut_14 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨97,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_14 x+line_39 x)-((-2:ℝ)*cut_14 x+line_13 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨97,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_13,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_118 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_13 x+0 ≤ (-2:ℝ)*cut_13 x+line_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨98,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_13 x+line_15 x)-((1:ℝ)*cut_13 x+0) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨98,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_13,line_15,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_119 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_14 x+0 ≤ (-2:ℝ)*cut_14 x+line_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨99,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_14 x+line_15 x)-((1:ℝ)*cut_14 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨99,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_15,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_120 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_32 x ≤ cut_14 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨101,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_14 x)-(line_32 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨101,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_32,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_121 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_15 x ≤ line_34 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨102,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_34 x)-(cut_15 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨102,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_34,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_122 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_14 x+line_33 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨103,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_14 x+line_33 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨103,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_123 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_15 x+line_33 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨104,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_15 x+line_33 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨104,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_33,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_124 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_36 x ≤ cut_14 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨105,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_14 x)-(line_36 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨105,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_36,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_125 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_15 x ≤ line_38 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨106,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_38 x)-(cut_15 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨106,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_38,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_126 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_14 x+line_37 x ≤ (-2:ℝ)*cut_14 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_14 x+line_35 x)-((-2:ℝ)*cut_14 x+line_37 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_35,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_127 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_15 x+line_37 x ≤ (-2:ℝ)*cut_15 x+line_35 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_15 x+line_35 x)-((-2:ℝ)*cut_15 x+line_37 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_35,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_128 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_12 x ≤ cut_14 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨107,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_14 x)-(line_12 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨107,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_14,line_12,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_129 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_15 x ≤ line_14 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨108,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_14 x)-(cut_15 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨108,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_14,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_130 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_15 x+line_13 x ≤ (-2:ℝ)*cut_15 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨97,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_15 x+line_39 x)-((-2:ℝ)*cut_15 x+line_13 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨97,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_13,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_131 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_15 x+0 ≤ (-2:ℝ)*cut_15 x+line_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨109,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_15 x+line_15 x)-((1:ℝ)*cut_15 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨109,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_15,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_132 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_52 x ≤ cut_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨111,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_15 x)-(line_52 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨111,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_52,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_133 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_16 x ≤ line_54 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨112,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_54 x)-(cut_16 x) = (28:ℝ)*ConePolynomials.checkPolynomial ⟨112,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_54,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_134 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_15 x+line_53 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_15 x+line_53 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_53,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_135 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_16 x+line_53 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨110,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_16 x+line_53 x) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨110,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_53,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_136 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_36 x ≤ cut_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨113,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_15 x)-(line_36 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨113,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_36,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_137 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_16 x ≤ line_38 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨114,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_38 x)-(cut_16 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨114,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_38,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_138 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_15 x+line_37 x ≤ (-3:ℝ)*cut_15 x+line_55 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨115,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_15 x+line_55 x)-((-2:ℝ)*cut_15 x+line_37 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨115,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_37,line_55,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_139 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_16 x+line_37 x ≤ (-3:ℝ)*cut_16 x+line_55 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨116,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_16 x+line_55 x)-((-2:ℝ)*cut_16 x+line_37 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨116,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_37,line_55,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_140 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_12 x ≤ cut_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨117,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_15 x)-(line_12 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨117,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_15,line_12,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_141 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_16 x ≤ line_14 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨118,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_14 x)-(cut_16 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨118,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_14,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_142 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_16 x+line_13 x ≤ (-2:ℝ)*cut_16 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨97,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_16 x+line_39 x)-((-2:ℝ)*cut_16 x+line_13 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨97,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_13,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_143 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_16 x+0 ≤ (-2:ℝ)*cut_16 x+line_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨119,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_16 x+line_15 x)-((1:ℝ)*cut_16 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨119,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_15,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_144 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_176 x ≤ cut_16 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨121,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_16 x)-(line_176 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨121,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_176,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_145 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_17 x ≤ line_178 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨122,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_178 x)-(cut_17 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨122,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_178,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_146 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_16 x+line_177 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_16 x+line_177 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_177,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_147 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_17 x+line_177 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨120,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_17 x+line_177 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨120,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_177,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_148 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_36 x ≤ cut_16 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨123,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_16 x)-(line_36 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨123,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_36,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_149 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_17 x ≤ line_38 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨124,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_38 x)-(cut_17 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨124,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_38,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_150 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_16 x+line_37 x ≤ (-3:ℝ)*cut_16 x+line_179 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨125,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_16 x+line_179 x)-((-2:ℝ)*cut_16 x+line_37 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨125,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_179,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_151 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_17 x+line_37 x ≤ (-3:ℝ)*cut_17 x+line_179 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨126,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_17 x+line_179 x)-((-2:ℝ)*cut_17 x+line_37 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨126,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_179,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_152 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_12 x ≤ cut_16 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨127,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_16 x)-(line_12 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨127,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_16,line_12,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_153 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_17 x ≤ line_14 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨128,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_14 x)-(cut_17 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨128,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_14,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_154 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_17 x+line_13 x ≤ (-2:ℝ)*cut_17 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨97,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_17 x+line_39 x)-((-2:ℝ)*cut_17 x+line_13 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨97,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_13,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_155 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_17 x+0 ≤ (-2:ℝ)*cut_17 x+line_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨129,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_17 x+line_15 x)-((1:ℝ)*cut_17 x+0) = ((105:ℝ)/2)*ConePolynomials.checkPolynomial ⟨129,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_15,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_156 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_36 x ≤ cut_17 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨131,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_17 x)-(line_36 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨131,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_36,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_157 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_18 x ≤ line_38 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨132,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_38 x)-(cut_18 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨132,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_38,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_158 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_17 x+line_37 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_17 x+line_37 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_159 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_18 x+line_37 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨130,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_18 x+line_37 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨130,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_160 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_12 x ≤ cut_17 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨133,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_17 x)-(line_12 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨133,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_17,line_12,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_161 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_18 x ≤ line_14 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨134,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_14 x)-(cut_18 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨134,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_14,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_162 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_18 x+line_13 x ≤ (-2:ℝ)*cut_18 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨97,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_18 x+line_39 x)-((-2:ℝ)*cut_18 x+line_13 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨97,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_13,line_39,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_163 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_18 x+0 ≤ (-2:ℝ)*cut_18 x+line_15 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨135,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_18 x+line_15 x)-((1:ℝ)*cut_18 x+0) = (84:ℝ)*ConePolynomials.checkPolynomial ⟨135,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_15,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_164 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_36 x ≤ cut_18 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨56,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_18 x)-(line_36 x) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨56,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_36,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_165 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_19 x ≤ line_38 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨137,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_38 x)-(cut_19 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨137,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_19,line_38,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_166 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_19 x+line_37 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨138,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_19 x+line_37 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨138,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_19,line_37,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_167 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_40 x ≤ cut_18 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_18 x)-(line_40 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_40,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_168 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_19 x ≤ line_42 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨139,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_42 x)-(cut_19 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨139,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_19,line_42,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_169 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_18 x+line_41 x ≤ (-2:ℝ)*cut_18 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_18 x+line_39 x)-((-2:ℝ)*cut_18 x+line_41 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_39,line_41,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_170 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_19 x+line_41 x ≤ (-2:ℝ)*cut_19 x+line_39 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_19 x+line_39 x)-((-2:ℝ)*cut_19 x+line_41 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_19,line_39,line_41,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_171 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_18 x+0 ≤ (-2:ℝ)*cut_18 x+line_43 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨140,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_18 x+line_43 x)-((1:ℝ)*cut_18 x+0) = (84:ℝ)*ConePolynomials.checkPolynomial ⟨140,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_18,line_43,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_172 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_19 x+0 ≤ (-2:ℝ)*cut_19 x+line_43 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨141,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_19 x+line_43 x)-((1:ℝ)*cut_19 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨141,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_19,line_43,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_173 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_8 x ≤ cut_19 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_19 x)-(line_8 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_19,line_8,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_174 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_20 x ≤ line_10 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨143,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_10 x)-(cut_20 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨143,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_20,line_10,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_175 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_19 x+line_9 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨144,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-1:ℝ)*cut_19 x+line_9 x) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨144,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_19,line_9,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_176 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_20 x+line_9 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨145,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-1:ℝ)*cut_20 x+line_9 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨145,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_20,line_9,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_177 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_19 x+0 ≤ (-1:ℝ)*cut_19 x+line_11 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨146,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-1:ℝ)*cut_19 x+line_11 x)-((1:ℝ)*cut_19 x+0) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨146,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_19,line_11,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_178 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (1:ℝ)*cut_20 x+0 ≤ (-1:ℝ)*cut_20 x+line_11 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨147,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-1:ℝ)*cut_20 x+line_11 x)-((1:ℝ)*cut_20 x+0) = (679:ℝ)*ConePolynomials.checkPolynomial ⟨147,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_20,line_11,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_179 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_8 x ≤ cut_20 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨142,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_20 x)-(line_8 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨142,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_20,line_8,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_180 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_21 x ≤ line_10 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨149,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_10 x)-(cut_21 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨149,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_21,line_10,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_181 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_21 x+line_9 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨150,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-1:ℝ)*cut_21 x+line_9 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨150,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_21,line_9,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_182 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_20 x+line_3 x ≤ (-1:ℝ)*cut_20 x+line_11 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨147,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-1:ℝ)*cut_20 x+line_11 x)-((-1:ℝ)*cut_20 x+line_3 x) = (679:ℝ)*ConePolynomials.checkPolynomial ⟨147,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_20,line_11,line_3,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_183 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_21 x+line_3 x ≤ (-1:ℝ)*cut_21 x+line_11 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨147,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-1:ℝ)*cut_21 x+line_11 x)-((-1:ℝ)*cut_21 x+line_3 x) = (679:ℝ)*ConePolynomials.checkPolynomial ⟨147,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_21,line_11,line_3,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_184 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_40 x ≤ cut_21 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨151,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_21 x)-(line_40 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨151,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_21,line_40,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_185 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_22 x ≤ line_42 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨152,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_42 x)-(cut_22 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨152,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_22,line_42,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_186 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_21 x+line_41 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_21 x+line_41 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_21,line_41,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_187 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_22 x+line_41 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨55,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_22 x+line_41 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨55,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_22,line_41,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_188 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_21 x+line_3 x ≤ (-2:ℝ)*cut_21 x+line_43 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨153,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_21 x+line_43 x)-((-1:ℝ)*cut_21 x+line_3 x) = ((7:ℝ)/2)*ConePolynomials.checkPolynomial ⟨153,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_21,line_3,line_43,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_189 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_22 x+line_3 x ≤ (-2:ℝ)*cut_22 x+line_43 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨154,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_22 x+line_43 x)-((-1:ℝ)*cut_22 x+line_3 x) = ((7:ℝ)/2)*ConePolynomials.checkPolynomial ⟨154,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_22,line_3,line_43,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_190 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_8 x ≤ cut_22 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨156,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_22 x)-(line_8 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨156,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_22,line_8,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_191 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_23 x ≤ line_10 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨157,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_10 x)-(cut_23 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨157,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_23,line_10,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_192 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_22 x+line_9 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨158,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-1:ℝ)*cut_22 x+line_9 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨158,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_22,line_9,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_193 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_23 x+line_9 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨159,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-1:ℝ)*cut_23 x+line_9 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨159,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_23,line_9,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_194 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_22 x+line_3 x ≤ (-1:ℝ)*cut_22 x+line_11 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨147,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-1:ℝ)*cut_22 x+line_11 x)-((-1:ℝ)*cut_22 x+line_3 x) = (679:ℝ)*ConePolynomials.checkPolynomial ⟨147,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_22,line_11,line_3,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_195 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_23 x+line_3 x ≤ (-1:ℝ)*cut_23 x+line_11 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨147,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-1:ℝ)*cut_23 x+line_11 x)-((-1:ℝ)*cut_23 x+line_3 x) = (679:ℝ)*ConePolynomials.checkPolynomial ⟨147,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_23,line_11,line_3,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_196 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_16 x ≤ cut_23 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨161,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_23 x)-(line_16 x) = ((21:ℝ)/2)*ConePolynomials.checkPolynomial ⟨161,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_23,line_16,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_197 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_24 x ≤ line_18 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨134,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_18 x)-(cut_24 x) = (42:ℝ)*ConePolynomials.checkPolynomial ⟨134,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_24,line_18,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_198 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_23 x+line_17 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_23 x+line_17 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_23,line_17,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_199 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_24 x+line_17 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨160,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_24 x+line_17 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨160,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_24,line_17,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_200 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_23 x+line_3 x ≤ (-2:ℝ)*cut_23 x+line_19 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨162,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_23 x+line_19 x)-((-1:ℝ)*cut_23 x+line_3 x) = ((7:ℝ)/2)*ConePolynomials.checkPolynomial ⟨162,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_23,line_19,line_3,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_201 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_24 x+line_3 x ≤ (-2:ℝ)*cut_24 x+line_19 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨163,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_24 x+line_19 x)-((-1:ℝ)*cut_24 x+line_3 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨163,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_24,line_19,line_3,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_202 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_44 x ≤ cut_24 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_24 x)-(line_44 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_24,line_44,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_203 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_25 x ≤ line_46 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨165,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_46 x)-(cut_25 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨165,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_25,line_46,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_204 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_24 x+line_45 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨130,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_24 x+line_45 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨130,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_24,line_45,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_205 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-2:ℝ)*cut_25 x+line_45 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨166,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-2:ℝ)*cut_25 x+line_45 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨166,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_25,line_45,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_206 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_24 x+line_3 x ≤ (-2:ℝ)*cut_24 x+line_47 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨167,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_24 x+line_47 x)-((-1:ℝ)*cut_24 x+line_3 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨167,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_24,line_3,line_47,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_207 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_25 x+line_3 x ≤ (-2:ℝ)*cut_25 x+line_47 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨168,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-2:ℝ)*cut_25 x+line_47 x)-((-1:ℝ)*cut_25 x+line_3 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨168,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_25,line_3,line_47,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_208 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_240 x ≤ cut_25 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨170,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_25 x)-(line_240 x) = (14:ℝ)*ConePolynomials.checkPolynomial ⟨170,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_25,line_240,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_209 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_26 x ≤ line_242 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨171,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_242 x)-(cut_26 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨171,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_26,line_242,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_210 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_25 x+line_241 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_25 x+line_241 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_25,line_241,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_211 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-3:ℝ)*cut_26 x+line_241 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨169,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-3:ℝ)*cut_26 x+line_241 x) = (21:ℝ)*ConePolynomials.checkPolynomial ⟨169,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_26,line_241,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_212 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_25 x+line_3 x ≤ (-3:ℝ)*cut_25 x+line_243 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨172,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_25 x+line_243 x)-((-1:ℝ)*cut_25 x+line_3 x) = (35:ℝ)*ConePolynomials.checkPolynomial ⟨172,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_25,line_243,line_3,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_213 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_26 x+line_3 x ≤ (-3:ℝ)*cut_26 x+line_243 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨173,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-3:ℝ)*cut_26 x+line_243 x)-((-1:ℝ)*cut_26 x+line_3 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨173,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_26,line_243,line_3,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_214 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    line_4 x ≤ cut_26 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨175,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (cut_26 x)-(line_4 x) = (2100:ℝ)*ConePolynomials.checkPolynomial ⟨175,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_26,line_4,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_215 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    cut_27 x ≤ line_6 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨176,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (line_6 x)-(cut_27 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨176,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_27,line_6,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_216 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_26 x+line_5 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨12,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-1:ℝ)*cut_26 x+line_5 x) = (1:ℝ)*ConePolynomials.checkPolynomial ⟨12,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_26,line_5,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_217 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_27 x+line_5 x ≤ 0 := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨174,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : (0)-((-1:ℝ)*cut_27 x+line_5 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨174,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_27,line_5,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_218 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_26 x+line_3 x ≤ (-1:ℝ)*cut_26 x+line_7 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨177,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-1:ℝ)*cut_26 x+line_7 x)-((-1:ℝ)*cut_26 x+line_3 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨177,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_26,line_3,line_7,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

private theorem gap_219 {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (-1:ℝ)*cut_27 x+line_3 x ≤ (-1:ℝ)*cut_27 x+line_7 x := by
  have hz : 0 ≤ 3-x := by linarith
  have hz1 : 3-x ≤ 1/1000 := by linarith
  have hp := ConePolynomials.all_checks ⟨177,by decide⟩ (3-x) hz hz1
  have hD : 0 < denominator x := denominator_pos (by linarith)
  have he : ((-1:ℝ)*cut_27 x+line_7 x)-((-1:ℝ)*cut_27 x+line_3 x) = (7:ℝ)*ConePolynomials.checkPolynomial ⟨177,by decide⟩ (3-x) / denominator x := by
    dsimp [cut_27,line_3,line_7,ConePolynomials.checkPolynomial]
    ring
  rw [← sub_nonneg,he]
  exact div_nonneg (mul_nonneg (by norm_num) hp) hD.le

theorem line_three_eq {x : ℝ} (hx : 1 < x) : line_3 x = 1/3 := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  dsimp [line_3,denominator]
  field_simp [hx0,hx1]
  ring

theorem cut_first_eq {x : ℝ} (hx : 1 < x) : cut_0 x = 1/28 := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  dsimp [cut_0,denominator]
  field_simp [hx0,hx1]
  ring

theorem cut_last_eq {x : ℝ} (hx : 1 < x) : cut_27 x = 1/3 := by
  exact line_three_eq hx

theorem strip_0 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_0 x ≤ u) (huR : u ≤ cut_1 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_104 x ≤ u := ( gap_0 hl hr).trans huL
  have hhigh0 : u ≤ line_106 x := huR.trans (gap_1 hl hr)
  have hstart : (-3:ℝ)*u+line_105 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_105 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_2 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_3 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_108 x ≤ u := ( gap_4 hl hr).trans huL
  have hhigh1 : u ≤ line_110 x := huR.trans (gap_5 hl hr)
  have hlink1 : (-3:ℝ)*u+line_109 x ≤ (-3:ℝ)*u+line_107 x :=
    affine_le_on_interval huL huR (gap_6 hl hr) (gap_7 hl hr)
  have hend : u ≤ (-3:ℝ)*u+line_111 x := by
    have h := affine_le_on_interval huL huR (gap_8 hl hr) (gap_9 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_25 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_26 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_1 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_1 x ≤ u) (huR : u ≤ cut_2 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_108 x ≤ u := ( gap_10 hl hr).trans huL
  have hhigh0 : u ≤ line_110 x := huR.trans (gap_11 hl hr)
  have hstart : (-3:ℝ)*u+line_109 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_109 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_12 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_13 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : u ≤ (-3:ℝ)*u+line_111 x := by
    have h := affine_le_on_interval huL huR (gap_9 hl hr) (gap_14 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_26 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_2 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_2 x ≤ u) (huR : u ≤ cut_3 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_108 x ≤ u := ( gap_15 hl hr).trans huL
  have hhigh0 : u ≤ line_110 x := huR.trans (gap_16 hl hr)
  have hstart : (-3:ℝ)*u+line_109 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_109 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_13 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_17 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_28 x ≤ u := ( gap_18 hl hr).trans huL
  have hhigh1 : u ≤ line_30 x := huR.trans (gap_19 hl hr)
  have hlink1 : (-2:ℝ)*u+line_29 x ≤ (-3:ℝ)*u+line_111 x :=
    affine_le_on_interval huL huR (gap_20 hl hr) (gap_21 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_31 x := by
    have h := affine_le_on_interval huL huR (gap_22 hl hr) (gap_23 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_26 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_6 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_3 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_3 x ≤ u) (huR : u ≤ cut_4 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_108 x ≤ u := ( gap_24 hl hr).trans huL
  have hhigh0 : u ≤ line_110 x := huR.trans (gap_25 hl hr)
  have hstart : (-3:ℝ)*u+line_109 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_109 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_17 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_26 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_128 x ≤ u := ( gap_27 hl hr).trans huL
  have hhigh1 : u ≤ line_130 x := huR.trans (gap_28 hl hr)
  have hlink1 : (-3:ℝ)*u+line_129 x ≤ (-3:ℝ)*u+line_111 x :=
    affine_le_on_interval huL huR (gap_29 hl hr) (gap_30 hl hr)
  have hend : u ≤ (-3:ℝ)*u+line_131 x := by
    have h := affine_le_on_interval huL huR (gap_31 hl hr) (gap_32 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_26 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_31 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_4 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_4 x ≤ u) (huR : u ≤ cut_5 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_108 x ≤ u := ( gap_33 hl hr).trans huL
  have hhigh0 : u ≤ line_110 x := huR.trans (gap_34 hl hr)
  have hstart : (-3:ℝ)*u+line_109 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_109 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_26 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_35 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_128 x ≤ u := ( gap_36 hl hr).trans huL
  have hhigh1 : u ≤ line_130 x := huR.trans (gap_37 hl hr)
  have hlink1 : (-3:ℝ)*u+line_129 x ≤ (-3:ℝ)*u+line_111 x :=
    affine_le_on_interval huL huR (gap_30 hl hr) (gap_38 hl hr)
  have hlow2 : line_28 x ≤ u := ( gap_39 hl hr).trans huL
  have hhigh2 : u ≤ line_30 x := huR.trans (gap_40 hl hr)
  have hlink2 : (-2:ℝ)*u+line_29 x ≤ (-3:ℝ)*u+line_131 x :=
    affine_le_on_interval huL huR (gap_41 hl hr) (gap_42 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_31 x := by
    have h := affine_le_on_interval huL huR (gap_43 hl hr) (gap_44 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_three hstart hlink1 hlink2 hend hw hwtop with hmem | hmem | hmem
  · apply return_26 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_31 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩
  · apply return_6 (by linarith : 1<x)
    exact ⟨hlow2,by linarith [hmem.1],hhigh2,by linarith [hmem.2]⟩

theorem strip_5 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_5 x ≤ u) (huR : u ≤ cut_6 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_128 x ≤ u := ( gap_45 hl hr).trans huL
  have hhigh0 : u ≤ line_130 x := huR.trans (gap_46 hl hr)
  have hstart : (-3:ℝ)*u+line_129 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_129 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_47 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_48 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_28 x ≤ u := ( gap_49 hl hr).trans huL
  have hhigh1 : u ≤ line_30 x := huR.trans (gap_50 hl hr)
  have hlink1 : (-2:ℝ)*u+line_29 x ≤ (-3:ℝ)*u+line_131 x :=
    affine_le_on_interval huL huR (gap_42 hl hr) (gap_51 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_31 x := by
    have h := affine_le_on_interval huL huR (gap_44 hl hr) (gap_52 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_31 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_6 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_6 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_6 x ≤ u) (huR : u ≤ cut_7 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_28 x ≤ u := ( gap_53 hl hr).trans huL
  have hhigh0 : u ≤ line_30 x := huR.trans (gap_54 hl hr)
  have hstart : (-2:ℝ)*u+line_29 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_29 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_55 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_56 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : u ≤ (-2:ℝ)*u+line_31 x := by
    have h := affine_le_on_interval huL huR (gap_52 hl hr) (gap_57 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_6 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_7 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_7 x ≤ u) (huR : u ≤ cut_8 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_28 x ≤ u := ( gap_58 hl hr).trans huL
  have hhigh0 : u ≤ line_30 x := huR.trans (gap_59 hl hr)
  have hstart : (-2:ℝ)*u+line_29 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_29 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_56 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_60 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_32 x ≤ u := ( gap_61 hl hr).trans huL
  have hhigh1 : u ≤ line_34 x := huR.trans (gap_62 hl hr)
  have hlink1 : (-2:ℝ)*u+line_33 x ≤ (-2:ℝ)*u+line_31 x :=
    affine_le_on_interval huL huR (gap_63 hl hr) (gap_64 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_35 x := by
    have h := affine_le_on_interval huL huR (gap_65 hl hr) (gap_66 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_6 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_7 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_8 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_8 x ≤ u) (huR : u ≤ cut_9 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_144 x ≤ u := ( gap_67 hl hr).trans huL
  have hhigh0 : u ≤ line_146 x := huR.trans (gap_68 hl hr)
  have hstart : (-3:ℝ)*u+line_145 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_145 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_69 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_70 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_32 x ≤ u := ( gap_71 hl hr).trans huL
  have hhigh1 : u ≤ line_34 x := huR.trans (gap_72 hl hr)
  have hlink1 : (-2:ℝ)*u+line_33 x ≤ (-3:ℝ)*u+line_147 x :=
    affine_le_on_interval huL huR (gap_73 hl hr) (gap_74 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_35 x := by
    have h := affine_le_on_interval huL huR (gap_66 hl hr) (gap_75 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_35 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_7 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_9 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_9 x ≤ u) (huR : u ≤ cut_10 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_120 x ≤ u := ( gap_76 hl hr).trans huL
  have hhigh0 : u ≤ line_122 x := huR.trans (gap_77 hl hr)
  have hstart : (-3:ℝ)*u+line_121 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_121 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_78 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_79 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_32 x ≤ u := ( gap_80 hl hr).trans huL
  have hhigh1 : u ≤ line_34 x := huR.trans (gap_81 hl hr)
  have hlink1 : (-2:ℝ)*u+line_33 x ≤ (-3:ℝ)*u+line_123 x :=
    affine_le_on_interval huL huR (gap_82 hl hr) (gap_83 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_35 x := by
    have h := affine_le_on_interval huL huR (gap_75 hl hr) (gap_84 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_29 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_7 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_10 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_10 x ≤ u) (huR : u ≤ cut_11 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_32 x ≤ u := ( gap_85 hl hr).trans huL
  have hhigh0 : u ≤ line_34 x := huR.trans (gap_86 hl hr)
  have hstart : (-2:ℝ)*u+line_33 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_33 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_87 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_88 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : u ≤ (-2:ℝ)*u+line_35 x := by
    have h := affine_le_on_interval huL huR (gap_84 hl hr) (gap_89 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_7 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_11 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_11 x ≤ u) (huR : u ≤ cut_12 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_32 x ≤ u := ( gap_90 hl hr).trans huL
  have hhigh0 : u ≤ line_34 x := huR.trans (gap_91 hl hr)
  have hstart : (-2:ℝ)*u+line_33 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_33 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_88 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_92 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_36 x ≤ u := ( gap_93 hl hr).trans huL
  have hhigh1 : u ≤ line_38 x := huR.trans (gap_94 hl hr)
  have hlink1 : (-2:ℝ)*u+line_37 x ≤ (-2:ℝ)*u+line_35 x :=
    affine_le_on_interval huL huR (gap_95 hl hr) (gap_96 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_39 x := by
    have h := affine_le_on_interval huL huR (gap_97 hl hr) (gap_98 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_7 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_8 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_12 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_12 x ≤ u) (huR : u ≤ cut_13 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_164 x ≤ u := ( gap_99 hl hr).trans huL
  have hhigh0 : u ≤ line_166 x := huR.trans (gap_100 hl hr)
  have hstart : (-3:ℝ)*u+line_165 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_165 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_101 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_102 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_36 x ≤ u := ( gap_103 hl hr).trans huL
  have hhigh1 : u ≤ line_38 x := huR.trans (gap_104 hl hr)
  have hlink1 : (-2:ℝ)*u+line_37 x ≤ (-3:ℝ)*u+line_167 x :=
    affine_le_on_interval huL huR (gap_105 hl hr) (gap_106 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_39 x := by
    have h := affine_le_on_interval huL huR (gap_98 hl hr) (gap_107 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_40 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_8 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_13 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_13 x ≤ u) (huR : u ≤ cut_14 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_164 x ≤ u := ( gap_108 hl hr).trans huL
  have hhigh0 : u ≤ line_166 x := huR.trans (gap_109 hl hr)
  have hstart : (-3:ℝ)*u+line_165 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_165 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_102 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_110 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_36 x ≤ u := ( gap_111 hl hr).trans huL
  have hhigh1 : u ≤ line_38 x := huR.trans (gap_112 hl hr)
  have hlink1 : (-2:ℝ)*u+line_37 x ≤ (-3:ℝ)*u+line_167 x :=
    affine_le_on_interval huL huR (gap_106 hl hr) (gap_113 hl hr)
  have hlow2 : line_12 x ≤ u := ( gap_114 hl hr).trans huL
  have hhigh2 : u ≤ line_14 x := huR.trans (gap_115 hl hr)
  have hlink2 : (-2:ℝ)*u+line_13 x ≤ (-2:ℝ)*u+line_39 x :=
    affine_le_on_interval huL huR (gap_116 hl hr) (gap_117 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_15 x := by
    have h := affine_le_on_interval huL huR (gap_118 hl hr) (gap_119 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_three hstart hlink1 hlink2 hend hw hwtop with hmem | hmem | hmem
  · apply return_40 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_8 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩
  · apply return_2 (by linarith : 1<x)
    exact ⟨hlow2,by linarith [hmem.1],hhigh2,by linarith [hmem.2]⟩

theorem strip_14 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_14 x ≤ u) (huR : u ≤ cut_15 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_32 x ≤ u := ( gap_120 hl hr).trans huL
  have hhigh0 : u ≤ line_34 x := huR.trans (gap_121 hl hr)
  have hstart : (-2:ℝ)*u+line_33 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_33 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_122 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_123 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_36 x ≤ u := ( gap_124 hl hr).trans huL
  have hhigh1 : u ≤ line_38 x := huR.trans (gap_125 hl hr)
  have hlink1 : (-2:ℝ)*u+line_37 x ≤ (-2:ℝ)*u+line_35 x :=
    affine_le_on_interval huL huR (gap_126 hl hr) (gap_127 hl hr)
  have hlow2 : line_12 x ≤ u := ( gap_128 hl hr).trans huL
  have hhigh2 : u ≤ line_14 x := huR.trans (gap_129 hl hr)
  have hlink2 : (-2:ℝ)*u+line_13 x ≤ (-2:ℝ)*u+line_39 x :=
    affine_le_on_interval huL huR (gap_117 hl hr) (gap_130 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_15 x := by
    have h := affine_le_on_interval huL huR (gap_119 hl hr) (gap_131 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_three hstart hlink1 hlink2 hend hw hwtop with hmem | hmem | hmem
  · apply return_7 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_8 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩
  · apply return_2 (by linarith : 1<x)
    exact ⟨hlow2,by linarith [hmem.1],hhigh2,by linarith [hmem.2]⟩

theorem strip_15 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_15 x ≤ u) (huR : u ≤ cut_16 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_52 x ≤ u := ( gap_132 hl hr).trans huL
  have hhigh0 : u ≤ line_54 x := huR.trans (gap_133 hl hr)
  have hstart : (-3:ℝ)*u+line_53 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_53 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_134 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_135 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_36 x ≤ u := ( gap_136 hl hr).trans huL
  have hhigh1 : u ≤ line_38 x := huR.trans (gap_137 hl hr)
  have hlink1 : (-2:ℝ)*u+line_37 x ≤ (-3:ℝ)*u+line_55 x :=
    affine_le_on_interval huL huR (gap_138 hl hr) (gap_139 hl hr)
  have hlow2 : line_12 x ≤ u := ( gap_140 hl hr).trans huL
  have hhigh2 : u ≤ line_14 x := huR.trans (gap_141 hl hr)
  have hlink2 : (-2:ℝ)*u+line_13 x ≤ (-2:ℝ)*u+line_39 x :=
    affine_le_on_interval huL huR (gap_130 hl hr) (gap_142 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_15 x := by
    have h := affine_le_on_interval huL huR (gap_131 hl hr) (gap_143 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_three hstart hlink1 hlink2 hend hw hwtop with hmem | hmem | hmem
  · apply return_12 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_8 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩
  · apply return_2 (by linarith : 1<x)
    exact ⟨hlow2,by linarith [hmem.1],hhigh2,by linarith [hmem.2]⟩

theorem strip_16 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_16 x ≤ u) (huR : u ≤ cut_17 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_176 x ≤ u := ( gap_144 hl hr).trans huL
  have hhigh0 : u ≤ line_178 x := huR.trans (gap_145 hl hr)
  have hstart : (-3:ℝ)*u+line_177 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_177 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_146 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_147 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_36 x ≤ u := ( gap_148 hl hr).trans huL
  have hhigh1 : u ≤ line_38 x := huR.trans (gap_149 hl hr)
  have hlink1 : (-2:ℝ)*u+line_37 x ≤ (-3:ℝ)*u+line_179 x :=
    affine_le_on_interval huL huR (gap_150 hl hr) (gap_151 hl hr)
  have hlow2 : line_12 x ≤ u := ( gap_152 hl hr).trans huL
  have hhigh2 : u ≤ line_14 x := huR.trans (gap_153 hl hr)
  have hlink2 : (-2:ℝ)*u+line_13 x ≤ (-2:ℝ)*u+line_39 x :=
    affine_le_on_interval huL huR (gap_142 hl hr) (gap_154 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_15 x := by
    have h := affine_le_on_interval huL huR (gap_143 hl hr) (gap_155 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_three hstart hlink1 hlink2 hend hw hwtop with hmem | hmem | hmem
  · apply return_43 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_8 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩
  · apply return_2 (by linarith : 1<x)
    exact ⟨hlow2,by linarith [hmem.1],hhigh2,by linarith [hmem.2]⟩

theorem strip_17 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_17 x ≤ u) (huR : u ≤ cut_18 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_36 x ≤ u := ( gap_156 hl hr).trans huL
  have hhigh0 : u ≤ line_38 x := huR.trans (gap_157 hl hr)
  have hstart : (-2:ℝ)*u+line_37 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_37 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_158 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_159 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_12 x ≤ u := ( gap_160 hl hr).trans huL
  have hhigh1 : u ≤ line_14 x := huR.trans (gap_161 hl hr)
  have hlink1 : (-2:ℝ)*u+line_13 x ≤ (-2:ℝ)*u+line_39 x :=
    affine_le_on_interval huL huR (gap_154 hl hr) (gap_162 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_15 x := by
    have h := affine_le_on_interval huL huR (gap_155 hl hr) (gap_163 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_8 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_2 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_18 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_18 x ≤ u) (huR : u ≤ cut_19 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_36 x ≤ u := ( gap_164 hl hr).trans huL
  have hhigh0 : u ≤ line_38 x := huR.trans (gap_165 hl hr)
  have hstart : (-2:ℝ)*u+line_37 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_37 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_159 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_166 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hlow1 : line_40 x ≤ u := ( gap_167 hl hr).trans huL
  have hhigh1 : u ≤ line_42 x := huR.trans (gap_168 hl hr)
  have hlink1 : (-2:ℝ)*u+line_41 x ≤ (-2:ℝ)*u+line_39 x :=
    affine_le_on_interval huL huR (gap_169 hl hr) (gap_170 hl hr)
  have hend : u ≤ (-2:ℝ)*u+line_43 x := by
    have h := affine_le_on_interval huL huR (gap_171 hl hr) (gap_172 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  rcases interval_cover_two hstart hlink1 hend hw hwtop with hmem | hmem
  · apply return_8 (by linarith : 1<x)
    exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩
  · apply return_9 (by linarith : 1<x)
    exact ⟨hlow1,by linarith [hmem.1],hhigh1,by linarith [hmem.2]⟩

theorem strip_19 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_19 x ≤ u) (huR : u ≤ cut_20 x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (_hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_8 x ≤ u := ( gap_173 hl hr).trans huL
  have hhigh0 : u ≤ line_10 x := huR.trans (gap_174 hl hr)
  have hstart : (-1:ℝ)*u+line_9 x ≤ 0 := by
    have h := affine_le_on_interval (a := -1) (b := line_9 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_175 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_176 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : u ≤ (-1:ℝ)*u+line_11 x := by
    have h := affine_le_on_interval huL huR (gap_177 hl hr) (gap_178 hl hr)
    linarith
  have hwtop : w ≤ u := hwu
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_1 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_20 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_20 x ≤ u) (huR : u ≤ cut_21 x)
    (hw : 0 ≤ w) (_hwu : w ≤ u) (hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_8 x ≤ u := ( gap_179 hl hr).trans huL
  have hhigh0 : u ≤ line_10 x := huR.trans (gap_180 hl hr)
  have hstart : (-1:ℝ)*u+line_9 x ≤ 0 := by
    have h := affine_le_on_interval (a := -1) (b := line_9 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_176 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_181 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : line_3 x-u ≤ (-1:ℝ)*u+line_11 x := by
    have h := affine_le_on_interval huL huR (gap_182 hl hr) (gap_183 hl hr)
    linarith
  have hwtop : w ≤ line_3 x-u := by rw [line_three_eq (by linarith : 1<x)]; linarith
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_1 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_21 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_21 x ≤ u) (huR : u ≤ cut_22 x)
    (hw : 0 ≤ w) (_hwu : w ≤ u) (hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_40 x ≤ u := ( gap_184 hl hr).trans huL
  have hhigh0 : u ≤ line_42 x := huR.trans (gap_185 hl hr)
  have hstart : (-2:ℝ)*u+line_41 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_41 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_186 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_187 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : line_3 x-u ≤ (-2:ℝ)*u+line_43 x := by
    have h := affine_le_on_interval huL huR (gap_188 hl hr) (gap_189 hl hr)
    linarith
  have hwtop : w ≤ line_3 x-u := by rw [line_three_eq (by linarith : 1<x)]; linarith
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_9 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_22 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_22 x ≤ u) (huR : u ≤ cut_23 x)
    (hw : 0 ≤ w) (_hwu : w ≤ u) (hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_8 x ≤ u := ( gap_190 hl hr).trans huL
  have hhigh0 : u ≤ line_10 x := huR.trans (gap_191 hl hr)
  have hstart : (-1:ℝ)*u+line_9 x ≤ 0 := by
    have h := affine_le_on_interval (a := -1) (b := line_9 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_192 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_193 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : line_3 x-u ≤ (-1:ℝ)*u+line_11 x := by
    have h := affine_le_on_interval huL huR (gap_194 hl hr) (gap_195 hl hr)
    linarith
  have hwtop : w ≤ line_3 x-u := by rw [line_three_eq (by linarith : 1<x)]; linarith
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_1 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_23 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_23 x ≤ u) (huR : u ≤ cut_24 x)
    (hw : 0 ≤ w) (_hwu : w ≤ u) (hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_16 x ≤ u := ( gap_196 hl hr).trans huL
  have hhigh0 : u ≤ line_18 x := huR.trans (gap_197 hl hr)
  have hstart : (-2:ℝ)*u+line_17 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_17 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_198 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_199 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : line_3 x-u ≤ (-2:ℝ)*u+line_19 x := by
    have h := affine_le_on_interval huL huR (gap_200 hl hr) (gap_201 hl hr)
    linarith
  have hwtop : w ≤ line_3 x-u := by rw [line_three_eq (by linarith : 1<x)]; linarith
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_3 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_24 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_24 x ≤ u) (huR : u ≤ cut_25 x)
    (hw : 0 ≤ w) (_hwu : w ≤ u) (hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_44 x ≤ u := ( gap_202 hl hr).trans huL
  have hhigh0 : u ≤ line_46 x := huR.trans (gap_203 hl hr)
  have hstart : (-2:ℝ)*u+line_45 x ≤ 0 := by
    have h := affine_le_on_interval (a := -2) (b := line_45 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_204 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_205 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : line_3 x-u ≤ (-2:ℝ)*u+line_47 x := by
    have h := affine_le_on_interval huL huR (gap_206 hl hr) (gap_207 hl hr)
    linarith
  have hwtop : w ≤ line_3 x-u := by rw [line_three_eq (by linarith : 1<x)]; linarith
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_10 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_25 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_25 x ≤ u) (huR : u ≤ cut_26 x)
    (hw : 0 ≤ w) (_hwu : w ≤ u) (hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_240 x ≤ u := ( gap_208 hl hr).trans huL
  have hhigh0 : u ≤ line_242 x := huR.trans (gap_209 hl hr)
  have hstart : (-3:ℝ)*u+line_241 x ≤ 0 := by
    have h := affine_le_on_interval (a := -3) (b := line_241 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_210 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_211 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : line_3 x-u ≤ (-3:ℝ)*u+line_243 x := by
    have h := affine_le_on_interval huL huR (gap_212 hl hr) (gap_213 hl hr)
    linarith
  have hwtop : w ≤ line_3 x-u := by rw [line_three_eq (by linarith : 1<x)]; linarith
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_59 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem strip_26 {x u w : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (huL : cut_26 x ≤ u) (huR : u ≤ cut_27 x)
    (hw : 0 ≤ w) (_hwu : w ≤ u) (hs : u+w ≤ 1/3) : HasReturn x u w := by
  have hlow0 : line_4 x ≤ u := ( gap_214 hl hr).trans huL
  have hhigh0 : u ≤ line_6 x := huR.trans (gap_215 hl hr)
  have hstart : (-1:ℝ)*u+line_5 x ≤ 0 := by
    have h := affine_le_on_interval (a := -1) (b := line_5 x) (c := 0) (d := 0) huL huR (by simpa only [zero_mul,zero_add] using (gap_216 hl hr)) (by simpa only [zero_mul,zero_add] using (gap_217 hl hr))
    simpa only [zero_mul,zero_add] using h
  have hend : line_3 x-u ≤ (-1:ℝ)*u+line_7 x := by
    have h := affine_le_on_interval huL huR (gap_218 hl hr) (gap_219 hl hr)
    linarith
  have hwtop : w ≤ line_3 x-u := by rw [line_three_eq (by linarith : 1<x)]; linarith
  have hmem := interval_cover_one hstart hend hw hwtop
  apply return_0 (by linarith : 1<x)
  exact ⟨hlow0,by linarith [hmem.1],hhigh0,by linarith [hmem.2]⟩

theorem compact_cone_return {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 1/28 ≤ u) (hw : 0 ≤ w) (hwu : w ≤ u) (hs : u+w ≤ 1/3) :
    HasReturn x u w := by
  have hx : 1 < x := by linarith
  have hfirst : cuts x 0 ≤ u := by simpa only [cuts,cut_first_eq hx] using hu
  have hlast : u ≤ cuts x (Fin.last 27) := by
    change u ≤ cut_27 x
    rw [cut_last_eq hx]
    linarith
  obtain ⟨i,hi⟩ := consecutive_cut_cover (by decide : 0<27) (cuts x) u hfirst hlast
  fin_cases i
  · exact strip_0 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_1 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_2 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_3 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_4 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_5 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_6 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_7 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_8 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_9 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_10 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_11 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_12 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_13 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_14 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_15 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_16 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_17 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_18 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_19 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_20 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_21 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_22 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_23 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_24 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_25 hl hr hi.1 hi.2 hw hwu hs
  · exact strip_26 hl hr hi.1 hi.2 hw hwu hs

end ArithmeticTopology.ConeCover
#print axioms ArithmeticTopology.ConeCover.compact_cone_return
