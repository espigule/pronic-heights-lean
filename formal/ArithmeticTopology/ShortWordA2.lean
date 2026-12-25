import ArithmeticTopology.ShortWordModel
import Mathlib.Tactic.Positivity

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ShortWordMargins
open CentralWords

private def certificate_A2_Vplus (q t : ℝ) : ℝ :=
    1 + 72807576319*(1-t)^4 + 249588145148*t*(1-t)^3 + 314003685882*t^2*(1-t)^2 + 170438179836*t^3*(1-t) + 33215259391*t^4 +
    (q-4)^1*(269176906752*(1-t)^4 + 923974990592*t*(1-t)^3 + 1163877696768*t^2*(1-t)^2 + 632430803200*t^3*(1-t) + 123351730944*t^4) +
    (q-4)^2*(461410499072*(1-t)^4 + 1585960926464*t*(1-t)^3 + 2000230304800*t^2*(1-t)^2 + 1088071941184*t^3*(1-t) + 212392719648*t^4) +
    (q-4)^3*(486033196544*(1-t)^4 + 1672892089600*t*(1-t)^3 + 2112565700416*t^2*(1-t)^2 + 1150466923312*t^3*(1-t) + 224760574256*t^4) +
    (q-4)^4*(351465352448*(1-t)^4 + 1211436279424*t*(1-t)^3 + 1531863818144*t^2*(1-t)^2 + 835215198000*t^3*(1-t) + 163322508579*t^4) +
    (q-4)^5*(184565118464*(1-t)^4 + 637096656896*t*(1-t)^3 + 806734477792*t^2*(1-t)^2 + 440415503488*t^3*(1-t) + 86212621416*t^4) +
    (q-4)^6*(72581148416*(1-t)^4 + 250922170752*t*(1-t)^3 + 318201453216*t^2*(1-t)^2 + 173954860072*t^3*(1-t) + 34094439440*t^4) +
    (q-4)^7*(21714123264*(1-t)^4 + 75185981312*t*(1-t)^3 + 95492975488*t^2*(1-t)^2 + 52283426160*t^3*(1-t) + 10262309776*t^4) +
    (q-4)^8*(4966192128*(1-t)^4 + 17223169664*t*(1-t)^3 + 21910481552*t^2*(1-t)^2 + 12016099264*t^3*(1-t) + 2362595296*t^4) +
    (q-4)^9*(864093440*(1-t)^4 + 3001610624*t*(1-t)^3 + 3824964480*t^2*(1-t)^2 + 2101462464*t^3*(1-t) + 414015168*t^4) +
    (q-4)^10*(112597504*(1-t)^4 + 391766080*t*(1-t)^3 + 500102384*t^2*(1-t)^2 + 275296288*t^3*(1-t) + 54362480*t^4) +
    (q-4)^11*(10655744*(1-t)^4 + 37134336*t*(1-t)^3 + 47488064*t^2*(1-t)^2 + 26196096*t^3*(1-t) + 5186624*t^4) +
    (q-4)^12*(692352*(1-t)^4 + 2416512*t*(1-t)^3 + 3095872*t^2*(1-t)^2 + 1711616*t^3*(1-t) + 339904*t^4) +
    (q-4)^13*(27648*(1-t)^4 + 96640*t*(1-t)^3 + 124032*t^2*(1-t)^2 + 68736*t^3*(1-t) + 13696*t^4) +
    (q-4)^14*(512*(1-t)^4 + 1792*t*(1-t)^3 + 2304*t^2*(1-t)^2 + 1280*t^3*(1-t) + 256*t^4)

theorem A2_Vplus {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < marginV q (coordA2 q t) (wordA2 q) 1 := by
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hshift : (0:ℝ) ≤ q-4 := by linarith
  have htc : 0 ≤ 1-t := by linarith
  have hid : 128*(q:ℝ)^12*(marginV q (coordA2 q t) (wordA2 q) 1) = certificate_A2_Vplus q t := by
    simp only [marginV, wordA2, run, step, coordA2_fraction hqne]
    unfold numeratorA2 certificate_A2_Vplus
    push_cast
    field_simp [hqne]
    ring
  have hp : 0 < certificate_A2_Vplus q t := by
    unfold certificate_A2_Vplus
    positivity
  have hd : (0:ℝ) < 128*(q:ℝ)^12 := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_A2_Vminus (q t : ℝ) : ℝ :=
    1 + 609520895*(1-t)^4 + 44617114620*t*(1-t)^3 + 128109510138*t^2*(1-t)^2 + 124840821756*t^3*(1-t) + 40738708735*t^4 +
    (q-4)^1*(2446220288*(1-t)^4 + 164094575872*t*(1-t)^3 + 470592240384*t^2*(1-t)^2 + 458792879872*t^3*(1-t) + 149848454400*t^4) +
    (q-4)^2*(4190799360*(1-t)^4 + 278549807872*t*(1-t)^3 + 799694107616*t^2*(1-t)^2 + 780649874368*t^3*(1-t) + 255314119392*t^4) +
    (q-4)^3*(4155111936*(1-t)^4 + 289547254528*t*(1-t)^3 + 833622481088*t^2*(1-t)^2 + 815344641232*t^3*(1-t) + 267113844432*t^4) +
    (q-4)^4*(2690142976*(1-t)^4 + 206085380480*t*(1-t)^3 + 595768189024*t^2*(1-t)^2 + 584105818320*t^3*(1-t) + 191732665053*t^4) +
    (q-4)^5*(1207159296*(1-t)^4 + 106328260608*t*(1-t)^3 + 308906608160*t^2*(1-t)^2 + 303681026944*t^3*(1-t) + 99895462808*t^4) +
    (q-4)^6*(386765056*(1-t)^4 + 41038939776*t*(1-t)^3 + 119874397536*t^2*(1-t)^2 + 118185163736*t^3*(1-t) + 38962930672*t^4) +
    (q-4)^7*(89409024*(1-t)^4 + 12045154432*t*(1-t)^3 + 35379238016*t^2*(1-t)^2 + 34981722768*t^3*(1-t) + 11558229104*t^4) +
    (q-4)^8*(14828544*(1-t)^4 + 2703174016*t*(1-t)^3 + 7982425456*t^2*(1-t)^2 + 7914766400*t^3*(1-t) + 2620686368*t^4) +
    (q-4)^9*(1722624*(1-t)^4 + 461853824*t*(1-t)^3 + 1370532480*t^2*(1-t)^2 + 1362402368*t^3*(1-t) + 452001088*t^4) +
    (q-4)^10*(133120*(1-t)^4 + 59167040*t*(1-t)^3 + 176313232*t^2*(1-t)^2 + 175658080*t^3*(1-t) + 58378768*t^4) +
    (q-4)^11*(6144*(1-t)^4 + 5513472*t*(1-t)^3 + 16484032*t^2*(1-t)^2 + 16452224*t^3*(1-t) + 5475520*t^4) +
    (q-4)^12*(128*(1-t)^4 + 353408*t*(1-t)^3 + 1059008*t^2*(1-t)^2 + 1058304*t^3*(1-t) + 352576*t^4) +
    (q-4)^13*(13952*t) +
    (q-4)^14*(256*t)

theorem A2_Vminus {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < marginV q (coordA2 q t) (wordA2 q) (-1) := by
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hshift : (0:ℝ) ≤ q-4 := by linarith
  have htc : 0 ≤ 1-t := by linarith
  have hid : 128*(q:ℝ)^12*(marginV q (coordA2 q t) (wordA2 q) (-1)) = certificate_A2_Vminus q t := by
    simp only [marginV, wordA2, run, step, coordA2_fraction hqne]
    unfold numeratorA2 certificate_A2_Vminus
    push_cast
    field_simp [hqne]
    ring
  have hp : 0 < certificate_A2_Vminus q t := by
    unfold certificate_A2_Vminus
    positivity
  have hd : (0:ℝ) < 128*(q:ℝ)^12 := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_A2_Splus (q t : ℝ) : ℝ :=
    1 + 10863935*(1-t)^3 + 22238397*t*(1-t)^2 + 12318141*t^2*(1-t) + 939583*t^3 +
    (q-4)^1*(28389952*(1-t)^3 + 57679920*t*(1-t)^2 + 31212576*t^2*(1-t) + 1914160*t^3) +
    (q-4)^2*(33429504*(1-t)^3 + 67513792*t*(1-t)^2 + 35795900*t^2*(1-t) + 1704268*t^3) +
    (q-4)^3*(23340528*(1-t)^3 + 46926752*t*(1-t)^2 + 24455716*t^2*(1-t) + 866049*t^3) +
    (q-4)^4*(10693824*(1-t)^3 + 21433496*t*(1-t)^2 + 11015284*t^2*(1-t) + 274694*t^3) +
    (q-4)^5*(3357552*(1-t)^3 + 6716888*t*(1-t)^2 + 3415147*t^2*(1-t) + 55679*t^3) +
    (q-4)^6*(731264*(1-t)^3 + 1461664*t*(1-t)^2 + 737450*t^2*(1-t) + 7042*t^3) +
    (q-4)^7*(109056*(1-t)^3 + 217960*t*(1-t)^2 + 109412*t^2*(1-t) + 508*t^3) +
    (q-4)^8*(10656*(1-t)^3 + 21304*t*(1-t)^2 + 10664*t^2*(1-t) + 16*t^3) +
    (q-4)^9*(616*(1-t)^3 + 1232*t*(1-t)^2 + 616*t^2*(1-t)) +
    (q-4)^10*(16*(1-t)^3 + 32*t*(1-t)^2 + 16*t^2*(1-t))

theorem A2_Splus {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < marginS q (coordA2 q t) (wordA2 q) 1 := by
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hshift : (0:ℝ) ≤ q-4 := by linarith
  have htc : 0 ≤ 1-t := by linarith
  have hid : 8*(q:ℝ)^9*(marginS q (coordA2 q t) (wordA2 q) 1) = certificate_A2_Splus q t := by
    simp only [marginS, wordA2, run, step, coordA2_fraction hqne]
    unfold numeratorA2 certificate_A2_Splus
    push_cast
    field_simp [hqne]
    ring
  have hp : 0 < certificate_A2_Splus q t := by
    unfold certificate_A2_Splus
    positivity
  have hd : (0:ℝ) < 8*(q:ℝ)^9 := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_A2_Sminus (q t : ℝ) : ℝ :=
    1 + 93993663*(1-t)^3 + 292334397*t*(1-t)^2 + 302254653*t^2*(1-t) + 103918015*t^3 +
    (q-4)^1*(266259904*(1-t)^3 + 826269648*t*(1-t)^2 + 852736992*t^2*(1-t) + 292735696*t^3) +
    (q-4)^2*(343009280*(1-t)^3 + 1061802560*t*(1-t)^2 + 1093520452*t^2*(1-t) + 374734516*t^3) +
    (q-4)^3*(265280016*(1-t)^3 + 818934880*t*(1-t)^2 + 841405916*t^2*(1-t) + 287754495*t^3) +
    (q-4)^4*(136860480*(1-t)^3 + 421229416*t*(1-t)^2 + 431647628*t^2*(1-t) + 147279610*t^3) +
    (q-4)^5*(49456272*(1-t)^3 + 151724584*t*(1-t)^2 + 155026325*t^2*(1-t) + 52758145*t^3) +
    (q-4)^6*(12773248*(1-t)^3 + 39051872*t*(1-t)^2 + 39776086*t^2*(1-t) + 13497470*t^3) +
    (q-4)^7*(2357760*(1-t)^3 + 7182488*t*(1-t)^2 + 7291036*t^2*(1-t) + 2466308*t^3) +
    (q-4)^8*(304800*(1-t)^3 + 925064*t*(1-t)^2 + 935704*t^2*(1-t) + 315440*t^3) +
    (q-4)^9*(26280 + 616*t) +
    (q-4)^10*(1360 + 16*t) +
    (q-4)^11*(32)

theorem A2_Sminus {q : ℤ} {t : ℝ} (hq : 4 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < marginS q (coordA2 q t) (wordA2 q) (-1) := by
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0:ℝ) < q := by linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hqpos
  have hshift : (0:ℝ) ≤ q-4 := by linarith
  have htc : 0 ≤ 1-t := by linarith
  have hid : 8*(q:ℝ)^9*(marginS q (coordA2 q t) (wordA2 q) (-1)) = certificate_A2_Sminus q t := by
    simp only [marginS, wordA2, run, step, coordA2_fraction hqne]
    unfold numeratorA2 certificate_A2_Sminus
    push_cast
    field_simp [hqne]
    ring
  have hp : 0 < certificate_A2_Sminus q t := by
    unfold certificate_A2_Sminus
    positivity
  have hd : (0:ℝ) < 8*(q:ℝ)^9 := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.ShortWordMargins
#print axioms ArithmeticTopology.ShortWordMargins.A2_Vplus
#print axioms ArithmeticTopology.ShortWordMargins.A2_Vminus
#print axioms ArithmeticTopology.ShortWordMargins.A2_Splus
#print axioms ArithmeticTopology.ShortWordMargins.A2_Sminus
