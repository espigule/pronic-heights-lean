import ArithmeticTopology.TerminalBounds

/-! Concrete dynamical binding of the 18 compact-cone words. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace ArithmeticTopology.ConeWords
open CentralWords TerminalRenewal TerminalWedge TerminalBounds

def denominator (x : ℝ) : ℝ := 2100*x^3*(x-1)^2
def margin (x : ℝ) : ℝ := (3-x)/100
def source (x : ℝ) (b : Bool) (u w : ℝ) : ℝ × ℝ :=
  if b then (centerP x+u-1,radiusV x+w-1)
  else (centerP x+u,radiusV x+w)
def marginRectangle (x : ℝ) (s : ℝ × ℝ) : Prop :=
  |s.1| ≤ 3/(x-1)-margin x ∧ |s.2| ≤ radiusV x-margin x
def HasReturn (x u w : ℝ) : Prop :=
  ∃ b : Bool, ∃ ds : List ℤ, Admissible ds ∧ 1 ≤ ds.length ∧ ds.length ≤ 3 ∧
    marginRectangle x (run x (source x b u w) ds)

theorem denominator_pos {x : ℝ} (hx : 1 < x) : 0 < denominator x := by
  unfold denominator
  have : 0 < x-1 := by linarith
  have : 0 < x := by linarith
  positivity

def line_0 (x : ℝ) : ℝ := ((8100:ℝ) + (-16200:ℝ)*(3-x)^1 + (12825:ℝ)*(3-x)^2 + (-5025:ℝ)*(3-x)^3 + (975:ℝ)*(3-x)^4 + (-75:ℝ)*(3-x)^5) / denominator x
def line_3 (x : ℝ) : ℝ := ((75600:ℝ) + (-151200:ℝ)*(3-x)^1 + (119700:ℝ)*(3-x)^2 + (-46900:ℝ)*(3-x)^3 + (9100:ℝ)*(3-x)^4 + (-700:ℝ)*(3-x)^5) / denominator x
def line_4 (x : ℝ) : ℝ := ((-113400:ℝ) + (95256:ℝ)*(3-x)^1 + (30240:ℝ)*(3-x)^2 + (-53823:ℝ)*(3-x)^3 + (18690:ℝ)*(3-x)^4 + (-2079:ℝ)*(3-x)^5) / denominator x
def line_5 (x : ℝ) : ℝ := ((75600:ℝ) + (-352044:ℝ)*(3-x)^1 + (397740:ℝ)*(3-x)^2 + (-196623:ℝ)*(3-x)^3 + (45990:ℝ)*(3-x)^4 + (-4179:ℝ)*(3-x)^5) / denominator x
def line_6 (x : ℝ) : ℝ := ((113400:ℝ) + (-170856:ℝ)*(3-x)^1 + (133560:ℝ)*(3-x)^2 + (-67977:ℝ)*(3-x)^3 + (19110:ℝ)*(3-x)^4 + (-2121:ℝ)*(3-x)^5) / denominator x
def line_7 (x : ℝ) : ℝ := ((151200:ℝ) + (-403956:ℝ)*(3-x)^1 + (408660:ℝ)*(3-x)^2 + (-198177:ℝ)*(3-x)^3 + (46410:ℝ)*(3-x)^4 + (-4221:ℝ)*(3-x)^5) / denominator x
def line_8 (x : ℝ) : ℝ := ((37800:ℝ) + (-81144:ℝ)*(3-x)^1 + (59640:ℝ)*(3-x)^2 + (-18123:ℝ)*(3-x)^3 + (1890:ℝ)*(3-x)^4 + (21:ℝ)*(3-x)^5) / denominator x
def line_9 (x : ℝ) : ℝ := ((-74844:ℝ)*(3-x)^1 + (68040:ℝ)*(3-x)^2 + (-20223:ℝ)*(3-x)^3 + (1890:ℝ)*(3-x)^4 + (21:ℝ)*(3-x)^5) / denominator x
def line_10 (x : ℝ) : ℝ := ((264600:ℝ) + (-347256:ℝ)*(3-x)^1 + (162960:ℝ)*(3-x)^2 + (-32277:ℝ)*(3-x)^3 + (2310:ℝ)*(3-x)^4 + (-21:ℝ)*(3-x)^5) / denominator x
def line_11 (x : ℝ) : ℝ := ((75600:ℝ) + (-126756:ℝ)*(3-x)^1 + (78960:ℝ)*(3-x)^2 + (-21777:ℝ)*(3-x)^3 + (2310:ℝ)*(3-x)^4 + (-21:ℝ)*(3-x)^5) / denominator x
def line_12 (x : ℝ) : ℝ := ((-37800:ℝ) + (-6048:ℝ)*(3-x)^1 + (75264:ℝ)*(3-x)^2 + (-60753:ℝ)*(3-x)^3 + (18879:ℝ)*(3-x)^4 + (-2100:ℝ)*(3-x)^5) / denominator x
def line_13 (x : ℝ) : ℝ := ((100800:ℝ) + (-411348:ℝ)*(3-x)^1 + (484764:ℝ)*(3-x)^2 + (-258153:ℝ)*(3-x)^3 + (65079:ℝ)*(3-x)^4 + (-6300:ℝ)*(3-x)^5) / denominator x
def line_14 (x : ℝ) : ℝ := ((37800:ℝ) + (-69552:ℝ)*(3-x)^1 + (88536:ℝ)*(3-x)^2 + (-61047:ℝ)*(3-x)^3 + (18921:ℝ)*(3-x)^4 + (-2100:ℝ)*(3-x)^5) / denominator x
def line_15 (x : ℝ) : ℝ := ((126000:ℝ) + (-420252:ℝ)*(3-x)^1 + (485436:ℝ)*(3-x)^2 + (-258447:ℝ)*(3-x)^3 + (65121:ℝ)*(3-x)^4 + (-6300:ℝ)*(3-x)^5) / denominator x
def line_16 (x : ℝ) : ℝ := ((-12600:ℝ) + (-39648:ℝ)*(3-x)^1 + (89964:ℝ)*(3-x)^2 + (-62853:ℝ)*(3-x)^3 + (18879:ℝ)*(3-x)^4 + (-2100:ℝ)*(3-x)^5) / denominator x
def line_17 (x : ℝ) : ℝ := ((126000:ℝ) + (-444948:ℝ)*(3-x)^1 + (499464:ℝ)*(3-x)^2 + (-260253:ℝ)*(3-x)^3 + (65079:ℝ)*(3-x)^4 + (-6300:ℝ)*(3-x)^5) / denominator x
def line_18 (x : ℝ) : ℝ := ((63000:ℝ) + (-103152:ℝ)*(3-x)^1 + (103236:ℝ)*(3-x)^2 + (-63147:ℝ)*(3-x)^3 + (18921:ℝ)*(3-x)^4 + (-2100:ℝ)*(3-x)^5) / denominator x
def line_19 (x : ℝ) : ℝ := ((151200:ℝ) + (-453852:ℝ)*(3-x)^1 + (500136:ℝ)*(3-x)^2 + (-260547:ℝ)*(3-x)^3 + (65121:ℝ)*(3-x)^4 + (-6300:ℝ)*(3-x)^5) / denominator x
def line_28 (x : ℝ) : ℝ := ((-37800:ℝ) + (19152:ℝ)*(3-x)^1 + (16464:ℝ)*(3-x)^2 + (-12453:ℝ)*(3-x)^3 + (2079:ℝ)*(3-x)^4) / denominator x
def line_29 (x : ℝ) : ℝ := ((25200:ℝ) + (-108948:ℝ)*(3-x)^1 + (96264:ℝ)*(3-x)^2 + (-33453:ℝ)*(3-x)^3 + (4179:ℝ)*(3-x)^4) / denominator x
def line_30 (x : ℝ) : ℝ := ((37800:ℝ) + (-44352:ℝ)*(3-x)^1 + (29736:ℝ)*(3-x)^2 + (-12747:ℝ)*(3-x)^3 + (2121:ℝ)*(3-x)^4) / denominator x
def line_31 (x : ℝ) : ℝ := ((50400:ℝ) + (-117852:ℝ)*(3-x)^1 + (96936:ℝ)*(3-x)^2 + (-33747:ℝ)*(3-x)^3 + (4221:ℝ)*(3-x)^4) / denominator x
def line_32 (x : ℝ) : ℝ := ((-12600:ℝ) + (-14448:ℝ)*(3-x)^1 + (31164:ℝ)*(3-x)^2 + (-14553:ℝ)*(3-x)^3 + (2079:ℝ)*(3-x)^4) / denominator x
def line_33 (x : ℝ) : ℝ := ((50400:ℝ) + (-142548:ℝ)*(3-x)^1 + (110964:ℝ)*(3-x)^2 + (-35553:ℝ)*(3-x)^3 + (4179:ℝ)*(3-x)^4) / denominator x
def line_34 (x : ℝ) : ℝ := ((63000:ℝ) + (-77952:ℝ)*(3-x)^1 + (44436:ℝ)*(3-x)^2 + (-14847:ℝ)*(3-x)^3 + (2121:ℝ)*(3-x)^4) / denominator x
def line_35 (x : ℝ) : ℝ := ((75600:ℝ) + (-151452:ℝ)*(3-x)^1 + (111636:ℝ)*(3-x)^2 + (-35847:ℝ)*(3-x)^3 + (4221:ℝ)*(3-x)^4) / denominator x
def line_36 (x : ℝ) : ℝ := ((12600:ℝ) + (-48048:ℝ)*(3-x)^1 + (45864:ℝ)*(3-x)^2 + (-16653:ℝ)*(3-x)^3 + (2079:ℝ)*(3-x)^4) / denominator x
def line_37 (x : ℝ) : ℝ := ((75600:ℝ) + (-176148:ℝ)*(3-x)^1 + (125664:ℝ)*(3-x)^2 + (-37653:ℝ)*(3-x)^3 + (4179:ℝ)*(3-x)^4) / denominator x
def line_38 (x : ℝ) : ℝ := ((88200:ℝ) + (-111552:ℝ)*(3-x)^1 + (59136:ℝ)*(3-x)^2 + (-16947:ℝ)*(3-x)^3 + (2121:ℝ)*(3-x)^4) / denominator x
def line_39 (x : ℝ) : ℝ := ((100800:ℝ) + (-185052:ℝ)*(3-x)^1 + (126336:ℝ)*(3-x)^2 + (-37947:ℝ)*(3-x)^3 + (4221:ℝ)*(3-x)^4) / denominator x
def line_40 (x : ℝ) : ℝ := ((37800:ℝ) + (-81648:ℝ)*(3-x)^1 + (60564:ℝ)*(3-x)^2 + (-18753:ℝ)*(3-x)^3 + (2079:ℝ)*(3-x)^4) / denominator x
def line_41 (x : ℝ) : ℝ := ((100800:ℝ) + (-209748:ℝ)*(3-x)^1 + (140364:ℝ)*(3-x)^2 + (-39753:ℝ)*(3-x)^3 + (4179:ℝ)*(3-x)^4) / denominator x
def line_42 (x : ℝ) : ℝ := ((113400:ℝ) + (-145152:ℝ)*(3-x)^1 + (73836:ℝ)*(3-x)^2 + (-19047:ℝ)*(3-x)^3 + (2121:ℝ)*(3-x)^4) / denominator x
def line_43 (x : ℝ) : ℝ := ((126000:ℝ) + (-218652:ℝ)*(3-x)^1 + (141036:ℝ)*(3-x)^2 + (-40047:ℝ)*(3-x)^3 + (4221:ℝ)*(3-x)^4) / denominator x
def line_44 (x : ℝ) : ℝ := ((63000:ℝ) + (-115248:ℝ)*(3-x)^1 + (75264:ℝ)*(3-x)^2 + (-20853:ℝ)*(3-x)^3 + (2079:ℝ)*(3-x)^4) / denominator x
def line_45 (x : ℝ) : ℝ := ((126000:ℝ) + (-243348:ℝ)*(3-x)^1 + (155064:ℝ)*(3-x)^2 + (-41853:ℝ)*(3-x)^3 + (4179:ℝ)*(3-x)^4) / denominator x
def line_46 (x : ℝ) : ℝ := ((138600:ℝ) + (-178752:ℝ)*(3-x)^1 + (88536:ℝ)*(3-x)^2 + (-21147:ℝ)*(3-x)^3 + (2121:ℝ)*(3-x)^4) / denominator x
def line_47 (x : ℝ) : ℝ := ((151200:ℝ) + (-252252:ℝ)*(3-x)^1 + (155736:ℝ)*(3-x)^2 + (-42147:ℝ)*(3-x)^3 + (4221:ℝ)*(3-x)^4) / denominator x
def line_52 (x : ℝ) : ℝ := ((12600:ℝ) + (-48216:ℝ)*(3-x)^1 + (79716:ℝ)*(3-x)^2 + (-58779:ℝ)*(3-x)^3 + (18900:ℝ)*(3-x)^4 + (-2100:ℝ)*(3-x)^5) / denominator x
def line_53 (x : ℝ) : ℝ := ((109200:ℝ) + (-436716:ℝ)*(3-x)^1 + (550116:ℝ)*(3-x)^2 + (-314979:ℝ)*(3-x)^3 + (84000:ℝ)*(3-x)^4 + (-8400:ℝ)*(3-x)^5) / denominator x
def line_54 (x : ℝ) : ℝ := ((37800:ℝ) + (-60984:ℝ)*(3-x)^1 + (79884:ℝ)*(3-x)^2 + (-58821:ℝ)*(3-x)^3 + (18900:ℝ)*(3-x)^4 + (-2100:ℝ)*(3-x)^5) / denominator x
def line_55 (x : ℝ) : ℝ := ((117600:ℝ) + (-436884:ℝ)*(3-x)^1 + (550284:ℝ)*(3-x)^2 + (-315021:ℝ)*(3-x)^3 + (84000:ℝ)*(3-x)^4 + (-8400:ℝ)*(3-x)^5) / denominator x
def line_104 (x : ℝ) : ℝ := ((-4200:ℝ) + (-6216:ℝ)*(3-x)^1 + (8316:ℝ)*(3-x)^2 + (-2079:ℝ)*(3-x)^3) / denominator x
def line_105 (x : ℝ) : ℝ := ((16800:ℝ) + (-41916:ℝ)*(3-x)^1 + (23016:ℝ)*(3-x)^2 + (-4179:ℝ)*(3-x)^3) / denominator x
def line_106 (x : ℝ) : ℝ := ((21000:ℝ) + (-18984:ℝ)*(3-x)^1 + (8484:ℝ)*(3-x)^2 + (-2121:ℝ)*(3-x)^3) / denominator x
def line_107 (x : ℝ) : ℝ := ((25200:ℝ) + (-42084:ℝ)*(3-x)^1 + (23184:ℝ)*(3-x)^2 + (-4221:ℝ)*(3-x)^3) / denominator x
def line_108 (x : ℝ) : ℝ := ((4200:ℝ) + (-14616:ℝ)*(3-x)^1 + (10416:ℝ)*(3-x)^2 + (-2079:ℝ)*(3-x)^3) / denominator x
def line_109 (x : ℝ) : ℝ := ((25200:ℝ) + (-50316:ℝ)*(3-x)^1 + (25116:ℝ)*(3-x)^2 + (-4179:ℝ)*(3-x)^3) / denominator x
def line_110 (x : ℝ) : ℝ := ((29400:ℝ) + (-27384:ℝ)*(3-x)^1 + (10584:ℝ)*(3-x)^2 + (-2121:ℝ)*(3-x)^3) / denominator x
def line_111 (x : ℝ) : ℝ := ((33600:ℝ) + (-50484:ℝ)*(3-x)^1 + (25284:ℝ)*(3-x)^2 + (-4221:ℝ)*(3-x)^3) / denominator x
def line_120 (x : ℝ) : ℝ := ((21000:ℝ) + (-39816:ℝ)*(3-x)^1 + (23016:ℝ)*(3-x)^2 + (-4179:ℝ)*(3-x)^3) / denominator x
def line_121 (x : ℝ) : ℝ := ((67200:ℝ) + (-109116:ℝ)*(3-x)^1 + (52416:ℝ)*(3-x)^2 + (-8379:ℝ)*(3-x)^3) / denominator x
def line_122 (x : ℝ) : ℝ := ((46200:ℝ) + (-52584:ℝ)*(3-x)^1 + (23184:ℝ)*(3-x)^2 + (-4221:ℝ)*(3-x)^3) / denominator x
def line_123 (x : ℝ) : ℝ := ((75600:ℝ) + (-109284:ℝ)*(3-x)^1 + (52584:ℝ)*(3-x)^2 + (-8421:ℝ)*(3-x)^3) / denominator x
def line_128 (x : ℝ) : ℝ := ((-12600:ℝ) + (-6216:ℝ)*(3-x)^1 + (23016:ℝ)*(3-x)^2 + (-12579:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_129 (x : ℝ) : ℝ := ((33600:ℝ) + (-125916:ℝ)*(3-x)^1 + (119616:ℝ)*(3-x)^2 + (-46179:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_130 (x : ℝ) : ℝ := ((12600:ℝ) + (-18984:ℝ)*(3-x)^1 + (23184:ℝ)*(3-x)^2 + (-12621:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_131 (x : ℝ) : ℝ := ((42000:ℝ) + (-126084:ℝ)*(3-x)^1 + (119784:ℝ)*(3-x)^2 + (-46221:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_144 (x : ℝ) : ℝ := ((21000:ℝ) + (-39816:ℝ)*(3-x)^1 + (31416:ℝ)*(3-x)^2 + (-12579:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_145 (x : ℝ) : ℝ := ((67200:ℝ) + (-159516:ℝ)*(3-x)^1 + (128016:ℝ)*(3-x)^2 + (-46179:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_146 (x : ℝ) : ℝ := ((46200:ℝ) + (-52584:ℝ)*(3-x)^1 + (31584:ℝ)*(3-x)^2 + (-12621:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_147 (x : ℝ) : ℝ := ((75600:ℝ) + (-159684:ℝ)*(3-x)^1 + (128184:ℝ)*(3-x)^2 + (-46221:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_164 (x : ℝ) : ℝ := ((29400:ℝ) + (-56616:ℝ)*(3-x)^1 + (41916:ℝ)*(3-x)^2 + (-14679:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_165 (x : ℝ) : ℝ := ((100800:ℝ) + (-209916:ℝ)*(3-x)^1 + (153216:ℝ)*(3-x)^2 + (-50379:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_166 (x : ℝ) : ℝ := ((54600:ℝ) + (-69384:ℝ)*(3-x)^1 + (42084:ℝ)*(3-x)^2 + (-14721:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_167 (x : ℝ) : ℝ := ((109200:ℝ) + (-210084:ℝ)*(3-x)^1 + (153384:ℝ)*(3-x)^2 + (-50421:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_176 (x : ℝ) : ℝ := ((12600:ℝ) + (-48216:ℝ)*(3-x)^1 + (46116:ℝ)*(3-x)^2 + (-16779:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_177 (x : ℝ) : ℝ := ((109200:ℝ) + (-235116:ℝ)*(3-x)^1 + (172116:ℝ)*(3-x)^2 + (-54579:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_178 (x : ℝ) : ℝ := ((37800:ℝ) + (-60984:ℝ)*(3-x)^1 + (46284:ℝ)*(3-x)^2 + (-16821:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_179 (x : ℝ) : ℝ := ((117600:ℝ) + (-235284:ℝ)*(3-x)^1 + (172284:ℝ)*(3-x)^2 + (-54621:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_240 (x : ℝ) : ℝ := ((71400:ℝ) + (-123816:ℝ)*(3-x)^1 + (77616:ℝ)*(3-x)^2 + (-20979:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_241 (x : ℝ) : ℝ := ((218400:ℝ) + (-377916:ℝ)*(3-x)^1 + (233016:ℝ)*(3-x)^2 + (-62979:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x
def line_242 (x : ℝ) : ℝ := ((96600:ℝ) + (-136584:ℝ)*(3-x)^1 + (77784:ℝ)*(3-x)^2 + (-21021:ℝ)*(3-x)^3 + (2100:ℝ)*(3-x)^4) / denominator x
def line_243 (x : ℝ) : ℝ := ((226800:ℝ) + (-378084:ℝ)*(3-x)^1 + (233184:ℝ)*(3-x)^2 + (-63021:ℝ)*(3-x)^3 + (6300:ℝ)*(3-x)^4) / denominator x

def region_0 (x u w : ℝ) : Prop :=
  line_4 x ≤ u ∧ line_5 x ≤ 1*u+w ∧
    u ≤ line_6 x ∧ 1*u+w ≤ line_7 x

theorem return_0 {x u w : ℝ} (hx : 1 < x) (h : region_0 x u w) :
    HasReturn x u w := by
  refine ⟨true,([-6] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^1 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^1*(u-line_4 x) = (run x (source x true u w) [-6]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_4,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^1*(1*u+w-line_5 x) = (run x (source x true u w) [-6]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_5,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^1*(line_6 x-u) = 3/(x-1)-margin x-(run x (source x true u w) [-6]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_6,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^1*(line_7 x-(1*u+w)) = radiusV x-margin x-(run x (source x true u w) [-6]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_7,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_1 (x u w : ℝ) : Prop :=
  line_8 x ≤ u ∧ line_9 x ≤ 1*u+w ∧
    u ≤ line_10 x ∧ 1*u+w ≤ line_11 x

theorem return_1 {x u w : ℝ} (hx : 1 < x) (h : region_1 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^1 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^1*(u-line_8 x) = (run x (source x false u w) [-1]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_8,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^1*(1*u+w-line_9 x) = (run x (source x false u w) [-1]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_9,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^1*(line_10 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_10,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^1*(line_11 x-(1*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_11,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_2 (x u w : ℝ) : Prop :=
  line_12 x ≤ u ∧ line_13 x ≤ 2*u+w ∧
    u ≤ line_14 x ∧ 2*u+w ≤ line_15 x

theorem return_2 {x u w : ℝ} (hx : 1 < x) (h : region_2 x u w) :
    HasReturn x u w := by
  refine ⟨true,([-6,0] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^2 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^2*(u-line_12 x) = (run x (source x true u w) [-6,0]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_12,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^2*(2*u+w-line_13 x) = (run x (source x true u w) [-6,0]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_13,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^2*(line_14 x-u) = 3/(x-1)-margin x-(run x (source x true u w) [-6,0]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_14,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^2*(line_15 x-(2*u+w)) = radiusV x-margin x-(run x (source x true u w) [-6,0]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_15,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_3 (x u w : ℝ) : Prop :=
  line_16 x ≤ u ∧ line_17 x ≤ 2*u+w ∧
    u ≤ line_18 x ∧ 2*u+w ≤ line_19 x

theorem return_3 {x u w : ℝ} (hx : 1 < x) (h : region_3 x u w) :
    HasReturn x u w := by
  refine ⟨true,([-6,1] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^2 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^2*(u-line_16 x) = (run x (source x true u w) [-6,1]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_16,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^2*(2*u+w-line_17 x) = (run x (source x true u w) [-6,1]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_17,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^2*(line_18 x-u) = 3/(x-1)-margin x-(run x (source x true u w) [-6,1]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_18,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^2*(line_19 x-(2*u+w)) = radiusV x-margin x-(run x (source x true u w) [-6,1]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_19,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_6 (x u w : ℝ) : Prop :=
  line_28 x ≤ u ∧ line_29 x ≤ 2*u+w ∧
    u ≤ line_30 x ∧ 2*u+w ≤ line_31 x

theorem return_6 {x u w : ℝ} (hx : 1 < x) (h : region_6 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-6] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^2 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^2*(u-line_28 x) = (run x (source x false u w) [-1,-6]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_28,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^2*(2*u+w-line_29 x) = (run x (source x false u w) [-1,-6]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_29,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^2*(line_30 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-6]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_30,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^2*(line_31 x-(2*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-6]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_31,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_7 (x u w : ℝ) : Prop :=
  line_32 x ≤ u ∧ line_33 x ≤ 2*u+w ∧
    u ≤ line_34 x ∧ 2*u+w ≤ line_35 x

theorem return_7 {x u w : ℝ} (hx : 1 < x) (h : region_7 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-5] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^2 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^2*(u-line_32 x) = (run x (source x false u w) [-1,-5]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_32,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^2*(2*u+w-line_33 x) = (run x (source x false u w) [-1,-5]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_33,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^2*(line_34 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-5]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_34,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^2*(line_35 x-(2*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-5]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_35,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_8 (x u w : ℝ) : Prop :=
  line_36 x ≤ u ∧ line_37 x ≤ 2*u+w ∧
    u ≤ line_38 x ∧ 2*u+w ≤ line_39 x

theorem return_8 {x u w : ℝ} (hx : 1 < x) (h : region_8 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-4] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^2 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^2*(u-line_36 x) = (run x (source x false u w) [-1,-4]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_36,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^2*(2*u+w-line_37 x) = (run x (source x false u w) [-1,-4]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_37,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^2*(line_38 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-4]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_38,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^2*(line_39 x-(2*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-4]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_39,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_9 (x u w : ℝ) : Prop :=
  line_40 x ≤ u ∧ line_41 x ≤ 2*u+w ∧
    u ≤ line_42 x ∧ 2*u+w ≤ line_43 x

theorem return_9 {x u w : ℝ} (hx : 1 < x) (h : region_9 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-3] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^2 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^2*(u-line_40 x) = (run x (source x false u w) [-1,-3]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_40,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^2*(2*u+w-line_41 x) = (run x (source x false u w) [-1,-3]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_41,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^2*(line_42 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-3]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_42,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^2*(line_43 x-(2*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-3]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_43,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_10 (x u w : ℝ) : Prop :=
  line_44 x ≤ u ∧ line_45 x ≤ 2*u+w ∧
    u ≤ line_46 x ∧ 2*u+w ≤ line_47 x

theorem return_10 {x u w : ℝ} (hx : 1 < x) (h : region_10 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-2] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^2 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^2*(u-line_44 x) = (run x (source x false u w) [-1,-2]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_44,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^2*(2*u+w-line_45 x) = (run x (source x false u w) [-1,-2]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_45,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^2*(line_46 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-2]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_46,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^2*(line_47 x-(2*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-2]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_47,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_12 (x u w : ℝ) : Prop :=
  line_52 x ≤ u ∧ line_53 x ≤ 3*u+w ∧
    u ≤ line_54 x ∧ 3*u+w ≤ line_55 x

theorem return_12 {x u w : ℝ} (hx : 1 < x) (h : region_12 x u w) :
    HasReturn x u w := by
  refine ⟨true,([-6,-1,6] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_52 x) = (run x (source x true u w) [-6,-1,6]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_52,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_53 x) = (run x (source x true u w) [-6,-1,6]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_53,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_54 x-u) = 3/(x-1)-margin x-(run x (source x true u w) [-6,-1,6]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_54,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_55 x-(3*u+w)) = radiusV x-margin x-(run x (source x true u w) [-6,-1,6]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_55,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_25 (x u w : ℝ) : Prop :=
  line_104 x ≤ u ∧ line_105 x ≤ 3*u+w ∧
    u ≤ line_106 x ∧ 3*u+w ≤ line_107 x

theorem return_25 {x u w : ℝ} (hx : 1 < x) (h : region_25 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-2,-1,-5] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_104 x) = (run x (source x false u w) [-2,-1,-5]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_104,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_105 x) = (run x (source x false u w) [-2,-1,-5]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_105,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_106 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-2,-1,-5]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_106,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_107 x-(3*u+w)) = radiusV x-margin x-(run x (source x false u w) [-2,-1,-5]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_107,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_26 (x u w : ℝ) : Prop :=
  line_108 x ≤ u ∧ line_109 x ≤ 3*u+w ∧
    u ≤ line_110 x ∧ 3*u+w ≤ line_111 x

theorem return_26 {x u w : ℝ} (hx : 1 < x) (h : region_26 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-2,-1,-4] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_108 x) = (run x (source x false u w) [-2,-1,-4]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_108,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_109 x) = (run x (source x false u w) [-2,-1,-4]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_109,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_110 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-2,-1,-4]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_110,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_111 x-(3*u+w)) = radiusV x-margin x-(run x (source x false u w) [-2,-1,-4]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_111,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_29 (x u w : ℝ) : Prop :=
  line_120 x ≤ u ∧ line_121 x ≤ 3*u+w ∧
    u ≤ line_122 x ∧ 3*u+w ≤ line_123 x

theorem return_29 {x u w : ℝ} (hx : 1 < x) (h : region_29 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-2,0,-5] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_120 x) = (run x (source x false u w) [-2,0,-5]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_120,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_121 x) = (run x (source x false u w) [-2,0,-5]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_121,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_122 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-2,0,-5]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_122,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_123 x-(3*u+w)) = radiusV x-margin x-(run x (source x false u w) [-2,0,-5]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_123,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_31 (x u w : ℝ) : Prop :=
  line_128 x ≤ u ∧ line_129 x ≤ 3*u+w ∧
    u ≤ line_130 x ∧ 3*u+w ≤ line_131 x

theorem return_31 {x u w : ℝ} (hx : 1 < x) (h : region_31 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-6,0] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_128 x) = (run x (source x false u w) [-1,-6,0]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_128,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_129 x) = (run x (source x false u w) [-1,-6,0]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_129,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_130 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-6,0]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_130,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_131 x-(3*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-6,0]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_131,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_35 (x u w : ℝ) : Prop :=
  line_144 x ≤ u ∧ line_145 x ≤ 3*u+w ∧
    u ≤ line_146 x ∧ 3*u+w ≤ line_147 x

theorem return_35 {x u w : ℝ} (hx : 1 < x) (h : region_35 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-6,4] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_144 x) = (run x (source x false u w) [-1,-6,4]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_144,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_145 x) = (run x (source x false u w) [-1,-6,4]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_145,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_146 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-6,4]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_146,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_147 x-(3*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-6,4]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_147,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_40 (x u w : ℝ) : Prop :=
  line_164 x ≤ u ∧ line_165 x ≤ 3*u+w ∧
    u ≤ line_166 x ∧ 3*u+w ≤ line_167 x

theorem return_40 {x u w : ℝ} (hx : 1 < x) (h : region_40 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-5,2] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_164 x) = (run x (source x false u w) [-1,-5,2]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_164,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_165 x) = (run x (source x false u w) [-1,-5,2]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_165,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_166 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-5,2]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_166,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_167 x-(3*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-5,2]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_167,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_43 (x u w : ℝ) : Prop :=
  line_176 x ≤ u ∧ line_177 x ≤ 3*u+w ∧
    u ≤ line_178 x ∧ 3*u+w ≤ line_179 x

theorem return_43 {x u w : ℝ} (hx : 1 < x) (h : region_43 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-4,-3] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_176 x) = (run x (source x false u w) [-1,-4,-3]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_176,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_177 x) = (run x (source x false u w) [-1,-4,-3]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_177,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_178 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-4,-3]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_178,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_179 x-(3*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-4,-3]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_179,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def region_59 (x u w : ℝ) : Prop :=
  line_240 x ≤ u ∧ line_241 x ≤ 3*u+w ∧
    u ≤ line_242 x ∧ 3*u+w ≤ line_243 x

theorem return_59 {x u w : ℝ} (hx : 1 < x) (h : region_59 x u w) :
    HasReturn x u w := by
  refine ⟨false,([-1,-2,-2] : List ℤ),?_,by decide,by decide,?_⟩
  · norm_num [Admissible]
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hxpow : 0 ≤ x^3 := by positivity
  rcases h with ⟨hlo,hvl,hhi,hvh⟩
  have he0 : x^3*(u-line_240 x) = (run x (source x false u w) [-1,-2,-2]).1+3/(x-1)-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_240,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh0 := mul_nonneg hxpow (sub_nonneg.mpr hlo)
  rw [he0] at hh0
  have he1 : x^3*(3*u+w-line_241 x) = (run x (source x false u w) [-1,-2,-2]).2+radiusV x-margin x := by
    dsimp [run,step,source,centerP,radiusV,margin,line_241,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh1 := mul_nonneg hxpow (sub_nonneg.mpr hvl)
  rw [he1] at hh1
  have he2 : x^3*(line_242 x-u) = 3/(x-1)-margin x-(run x (source x false u w) [-1,-2,-2]).1 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_242,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh2 := mul_nonneg hxpow (sub_nonneg.mpr hhi)
  rw [he2] at hh2
  have he3 : x^3*(line_243 x-(3*u+w)) = radiusV x-margin x-(run x (source x false u w) [-1,-2,-2]).2 := by
    dsimp [run,step,source,centerP,radiusV,margin,line_243,denominator]
    norm_num
    field_simp [hx0,hx1]
    ring
  have hh3 := mul_nonneg hxpow (sub_nonneg.mpr hvh)
  rw [he3] at hh3
  unfold marginRectangle
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem return_rectangle {x u w : ℝ} (hx : x ≤ 3) (h : HasReturn x u w) :
    ∃ b : Bool, ∃ ds : List ℤ, Admissible ds ∧ 1 ≤ ds.length ∧ ds.length ≤ 3 ∧
      rectangle x (run x (source x b u w) ds) := by
  obtain ⟨b,ds,hd,hn,hn3,hp,hv⟩ := h
  have hm : 0 ≤ margin x := by unfold margin; linarith
  exact ⟨b,ds,hd,hn,hn3,by constructor <;> linarith⟩

end ArithmeticTopology.ConeWords
