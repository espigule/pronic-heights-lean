import ArithmeticTopology.ShortWordModel
import Mathlib.Tactic.Positivity

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ShortWordMargins
open CentralWords

private def certificate_B2_Vplus (q t : ℝ) : ℝ :=
    1 + 16989202*(1-t)^4 + 54506908*t*(1-t)^3 + 62640762*t^2*(1-t)^2 + 29689852*t^3*(1-t) + 4567039*t^4 +
    (q-4)^1*(46270588*(1-t)^4 + 149751288*t*(1-t)^3 + 173949120*t^2*(1-t)^2 + 83677696*t^3*(1-t) + 13209600*t^4) +
    (q-4)^2*(56491758*(1-t)^4 + 184493492*t*(1-t)^3 + 216742888*t^2*(1-t)^2 + 105936512*t^3*(1-t) + 17195520*t^4) +
    (q-4)^3*(40709216*(1-t)^4 + 134181460*t*(1-t)^3 + 159487096*t^2*(1-t)^2 + 79252832*t^3*(1-t) + 13238016*t^4) +
    (q-4)^4*(19174015*(1-t)^4 + 63786732*t*(1-t)^3 + 76718512*t^2*(1-t)^2 + 38769904*t^3*(1-t) + 6664112*t^4) +
    (q-4)^5*(6167692*(1-t)^4 + 20707156*t*(1-t)^3 + 25201208*t^2*(1-t)^2 + 12951376*t^3*(1-t) + 2289632*t^4) +
    (q-4)^6*(1372284*(1-t)^4 + 4648816*t*(1-t)^3 + 5724124*t^2*(1-t)^2 + 2990920*t^3*(1-t) + 543328*t^4) +
    (q-4)^7*(208560*(1-t)^4 + 712712*t*(1-t)^3 + 887632*t^2*(1-t)^2 + 471368*t^3*(1-t) + 87888*t^4) +
    (q-4)^8*(20724*(1-t)^4 + 71416*t*(1-t)^3 + 89932*t^2*(1-t)^2 + 48512*t^3*(1-t) + 9272*t^4) +
    (q-4)^9*(1216*(1-t)^4 + 4224*t*(1-t)^3 + 5376*t^2*(1-t)^2 + 2944*t^3*(1-t) + 576*t^4) +
    (q-4)^10*(32*(1-t)^4 + 112*t*(1-t)^3 + 144*t^2*(1-t)^2 + 80*t^3*(1-t) + 16*t^4)

theorem B2_Vplus {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < marginV q (coordB2 q t) (wordB2 q) 1 := by
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hshift : (0:ℝ) ≤ q-4 := by linarith
  have htc : 0 ≤ 1-t := by linarith
  have hid : 8*(q:ℝ)^8*(marginV q (coordB2 q t) (wordB2 q) 1) = certificate_B2_Vplus q t := by
    simp only [marginV, wordB2, run, step, coordB2_fraction hqne]
    unfold numeratorB2 certificate_B2_Vplus
    push_cast
    field_simp [hqne]
    ring
  have hp : 0 < certificate_B2_Vplus q t := by
    unfold certificate_B2_Vplus
    positivity
  have hd : (0:ℝ) < 8*(q:ℝ)^8 := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_B2_Vminus (q t : ℝ) : ℝ :=
    1 + 1164268*(1-t)^4 + 18303580*t*(1-t)^3 + 46869882*t^2*(1-t)^2 + 43513852*t^3*(1-t) + 13783039*t^4 +
    (q-4)^1*(2520964*(1-t)^4 + 45775368*t*(1-t)^3 + 119881536*t^2*(1-t)^2 + 112569856*t^3*(1-t) + 35942400*t^4) +
    (q-4)^2*(2371858*(1-t)^4 + 51243596*t*(1-t)^3 + 137286680*t^2*(1-t)^2 + 130365824*t^3*(1-t) + 41950720*t^4) +
    (q-4)^3*(1266592*(1-t)^4 + 33844652*t*(1-t)^3 + 92736392*t^2*(1-t)^2 + 89019040*t^3*(1-t) + 28860672*t^4) +
    (q-4)^4*(419969*(1-t)^4 + 14621204*t*(1-t)^3 + 40941392*t^2*(1-t)^2 + 39702032*t^3*(1-t) + 12961872*t^4) +
    (q-4)^5*(88564*(1-t)^4 + 4322860*t*(1-t)^3 + 12351304*t^2*(1-t)^2 + 12088624*t^3*(1-t) + 3971616*t^4) +
    (q-4)^6*(11604*(1-t)^4 + 887168*t*(1-t)^3 + 2580500*t^2*(1-t)^2 + 2545928*t^3*(1-t) + 840992*t^4) +
    (q-4)^7*(864*(1-t)^4 + 125000*t*(1-t)^3 + 368960*t^2*(1-t)^2 + 366376*t^3*(1-t) + 121552*t^4) +
    (q-4)^8*(28*(1-t)^4 + 11592*t*(1-t)^3 + 34580*t^2*(1-t)^2 + 34496*t^3*(1-t) + 11480*t^4) +
    (q-4)^9*(640*t) +
    (q-4)^10*(16*t)

theorem B2_Vminus {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < marginV q (coordB2 q t) (wordB2 q) (-1) := by
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hshift : (0:ℝ) ≤ q-4 := by linarith
  have htc : 0 ≤ 1-t := by linarith
  have hid : 8*(q:ℝ)^8*(marginV q (coordB2 q t) (wordB2 q) (-1)) = certificate_B2_Vminus q t := by
    simp only [marginV, wordB2, run, step, coordB2_fraction hqne]
    unfold numeratorB2 certificate_B2_Vminus
    push_cast
    field_simp [hqne]
    ring
  have hp : 0 < certificate_B2_Vminus q t := by
    unfold certificate_B2_Vminus
    positivity
  have hd : (0:ℝ) < 8*(q:ℝ)^8 := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_B2_Splus (q t : ℝ) : ℝ :=
    1 + 102709*(1-t)^3 + 253053*t*(1-t)^2 + 201597*t^2*(1-t) + 51199*t^3 +
    (q-4)^1*(187074*(1-t)^3 + 459404*t*(1-t)^2 + 362752*t^2*(1-t) + 90368*t^3) +
    (q-4)^2*(145941*(1-t)^3 + 358043*t*(1-t)^2 + 281176*t^2*(1-t) + 69056*t^3) +
    (q-4)^3*(63162*(1-t)^3 + 155132*t*(1-t)^2 + 121588*t^2*(1-t) + 29616*t^3) +
    (q-4)^4*(16367*(1-t)^3 + 40315*t*(1-t)^2 + 31640*t^2*(1-t) + 7692*t^3) +
    (q-4)^5*(2538*(1-t)^3 + 6278*t*(1-t)^2 + 4948*t^2*(1-t) + 1208*t^3) +
    (q-4)^6*(218*(1-t)^3 + 542*t*(1-t)^2 + 430*t^2*(1-t) + 106*t^3) +
    (q-4)^7*(8*(1-t)^3 + 20*t*(1-t)^2 + 16*t^2*(1-t) + 4*t^3)

theorem B2_Splus {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < marginS q (coordB2 q t) (wordB2 q) 1 := by
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hshift : (0:ℝ) ≤ q-4 := by linarith
  have htc : 0 ≤ 1-t := by linarith
  have hid : 2*(q:ℝ)^6*(marginS q (coordB2 q t) (wordB2 q) 1) = certificate_B2_Splus q t := by
    simp only [marginS, wordB2, run, step, coordB2_fraction hqne]
    unfold numeratorB2 certificate_B2_Splus
    push_cast
    field_simp [hqne]
    ring
  have hp : 0 < certificate_B2_Splus q t := by
    unfold certificate_B2_Splus
    positivity
  have hd : (0:ℝ) < 2*(q:ℝ)^6 := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_B2_Sminus (q t : ℝ) : ℝ :=
    1 + 306889*(1-t)^3 + 975741*t*(1-t)^2 + 1027197*t^2*(1-t) + 358399*t^3 +
    (q-4)^1*(656702*(1-t)^3 + 2071924*t*(1-t)^2 + 2168576*t^2*(1-t) + 753408*t^3) +
    (q-4)^2*(614891*(1-t)^3 + 1924453*t*(1-t)^2 + 2001320*t^2*(1-t) + 691776*t^3) +
    (q-4)^3*(329030*(1-t)^3 + 1021444*t*(1-t)^2 + 1054988*t^2*(1-t) + 362576*t^3) +
    (q-4)^4*(110033*(1-t)^3 + 338885*t*(1-t)^2 + 347560*t^2*(1-t) + 118708*t^3) +
    (q-4)^5*(23542*(1-t)^3 + 71962*t*(1-t)^2 + 73292*t^2*(1-t) + 24872*t^3) +
    (q-4)^6*(3146 + 112*t) +
    (q-4)^7*(240 + 4*t) +
    (q-4)^8*(8)

theorem B2_Sminus {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < marginS q (coordB2 q t) (wordB2 q) (-1) := by
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hshift : (0:ℝ) ≤ q-4 := by linarith
  have htc : 0 ≤ 1-t := by linarith
  have hid : 2*(q:ℝ)^6*(marginS q (coordB2 q t) (wordB2 q) (-1)) = certificate_B2_Sminus q t := by
    simp only [marginS, wordB2, run, step, coordB2_fraction hqne]
    unfold numeratorB2 certificate_B2_Sminus
    push_cast
    field_simp [hqne]
    ring
  have hp : 0 < certificate_B2_Sminus q t := by
    unfold certificate_B2_Sminus
    positivity
  have hd : (0:ℝ) < 2*(q:ℝ)^6 := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.ShortWordMargins
#print axioms ArithmeticTopology.ShortWordMargins.B2_Vplus
#print axioms ArithmeticTopology.ShortWordMargins.B2_Vminus
#print axioms ArithmeticTopology.ShortWordMargins.B2_Splus
#print axioms ArithmeticTopology.ShortWordMargins.B2_Sminus
