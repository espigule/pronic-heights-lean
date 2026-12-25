import ArithmeticTopology.HeightSixEntryChunk00
import ArithmeticTopology.HeightSixEntryChunk01
import ArithmeticTopology.HeightSixEntryChunk02
import ArithmeticTopology.HeightSixEntryChunk03
import ArithmeticTopology.HeightSixEntryChunk04
import ArithmeticTopology.HeightSixEntryChunk05
import ArithmeticTopology.HeightSixEntryChunk06
import ArithmeticTopology.HeightSixEntryChunk07
import ArithmeticTopology.HeightSixEntryChunk08
import ArithmeticTopology.HeightSixEntryChunk09
import ArithmeticTopology.HeightSixEntryChunk10
import ArithmeticTopology.HeightSixEntryChunk11
import ArithmeticTopology.HeightSixEntryChunk12
import ArithmeticTopology.HeightSixEntryChunk13
import ArithmeticTopology.HeightSixEntryChunk14
import ArithmeticTopology.HeightSixEntryChunk15
import ArithmeticTopology.HeightSixEntryChunk16
import ArithmeticTopology.HeightSixEntryChunk17
import ArithmeticTopology.HeightSixEntryChunk18
import ArithmeticTopology.HeightSixEntryChunk19

namespace ArithmeticTopology.HeightSixAnalyticEntry
open HeightSixAnalyticWords
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact admissible entry into the trimmed rectangle, with square buffer 1/100. -/
theorem entry {x:ℝ} (hl:(137:ℝ)/50≤x) (hu:x≤(2999:ℝ)/1000) :
    ∃ ds : List ℤ, (∀ d∈ds, |d|≤6) ∧ ds.length≤16 ∧
      ∀ t : ℝ × ℝ, HeightSixJetPerturbation.close ((1:ℝ)/100) t
        (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep x (d:ℝ)) ds (1,1)) → t ∈ K x := by
  by_cases h0 : x≤((179763:ℝ)/64000)
  · exact entry_0 hl h0
  have l1 : ((179763:ℝ)/64000)≤x := le_of_lt (lt_of_not_ge h0)
  by_cases h1 : x≤((180281:ℝ)/64000)
  · exact entry_1 l1 h1
  have l2 : ((180281:ℝ)/64000)≤x := le_of_lt (lt_of_not_ge h1)
  by_cases h2 : x≤((180799:ℝ)/64000)
  · exact entry_2 l2 h2
  have l3 : ((180799:ℝ)/64000)≤x := le_of_lt (lt_of_not_ge h2)
  by_cases h3 : x≤((144691:ℝ)/51200)
  · exact entry_3 l3 h3
  have l4 : ((144691:ℝ)/51200)≤x := le_of_lt (lt_of_not_ge h3)
  by_cases h4 : x≤((1447169:ℝ)/512000)
  · exact entry_4 l4 h4
  have l5 : ((1447169:ℝ)/512000)≤x := le_of_lt (lt_of_not_ge h4)
  by_cases h5 : x≤((5789971:ℝ)/2048000)
  · exact entry_5 l5 h5
  have l6 : ((5789971:ℝ)/2048000)≤x := le_of_lt (lt_of_not_ge h5)
  by_cases h6 : x≤((579023:ℝ)/204800)
  · exact entry_6 l6 h6
  have l7 : ((579023:ℝ)/204800)≤x := le_of_lt (lt_of_not_ge h6)
  by_cases h7 : x≤((1447687:ℝ)/512000)
  · exact entry_7 l7 h7
  have l8 : ((1447687:ℝ)/512000)≤x := le_of_lt (lt_of_not_ge h7)
  by_cases h8 : x≤((2896151:ℝ)/1024000)
  · exact entry_8 l8 h8
  have l9 : ((2896151:ℝ)/1024000)≤x := le_of_lt (lt_of_not_ge h8)
  by_cases h9 : x≤((725527:ℝ)/256000)
  · exact entry_9 l9 h9
  have l10 : ((725527:ℝ)/256000)≤x := le_of_lt (lt_of_not_ge h9)
  by_cases h10 : x≤((91047:ℝ)/32000)
  · exact entry_10 l10 h10
  have l11 : ((91047:ℝ)/32000)≤x := le_of_lt (lt_of_not_ge h10)
  by_cases h11 : x≤((92601:ℝ)/32000)
  · exact entry_11 l11 h11
  have l12 : ((92601:ℝ)/32000)≤x := le_of_lt (lt_of_not_ge h11)
  by_cases h12 : x≤((752463:ℝ)/256000)
  · exact entry_12 l12 h12
  have l13 : ((752463:ℝ)/256000)≤x := le_of_lt (lt_of_not_ge h12)
  by_cases h13 : x≤((1505703:ℝ)/512000)
  · exact entry_13 l13 h13
  have l14 : ((1505703:ℝ)/512000)≤x := le_of_lt (lt_of_not_ge h13)
  by_cases h14 : x≤((752981:ℝ)/256000)
  · exact entry_14 l14 h14
  have l15 : ((752981:ℝ)/256000)≤x := le_of_lt (lt_of_not_ge h14)
  by_cases h15 : x≤((6026179:ℝ)/2048000)
  · exact entry_15 l15 h15
  have l16 : ((6026179:ℝ)/2048000)≤x := le_of_lt (lt_of_not_ge h15)
  by_cases h16 : x≤((9642249:ℝ)/3276800)
  · exact entry_16 l16 h16
  have l17 : ((9642249:ℝ)/3276800)≤x := le_of_lt (lt_of_not_ge h16)
  by_cases h17 : x≤((2410627:ℝ)/819200)
  · exact entry_17 l17 h17
  have l18 : ((2410627:ℝ)/819200)≤x := le_of_lt (lt_of_not_ge h17)
  by_cases h18 : x≤((24106529:ℝ)/8192000)
  · exact entry_18 l18 h18
  have l19 : ((24106529:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h18)
  by_cases h19 : x≤((771411:ℝ)/262144)
  · exact entry_19 l19 h19
  have l20 : ((771411:ℝ)/262144)≤x := le_of_lt (lt_of_not_ge h19)
  by_cases h20 : x≤((1506739:ℝ)/512000)
  · exact entry_20 l20 h20
  have l21 : ((1506739:ℝ)/512000)≤x := le_of_lt (lt_of_not_ge h20)
  by_cases h21 : x≤((1205443:ℝ)/409600)
  · exact entry_21 l21 h21
  have l22 : ((1205443:ℝ)/409600)≤x := le_of_lt (lt_of_not_ge h21)
  by_cases h22 : x≤((12054689:ℝ)/4096000)
  · exact entry_22 l22 h22
  have l23 : ((12054689:ℝ)/4096000)≤x := le_of_lt (lt_of_not_ge h22)
  by_cases h23 : x≤((24110673:ℝ)/8192000)
  · exact entry_23 l23 h23
  have l24 : ((24110673:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h23)
  by_cases h24 : x≤((192885643:ℝ)/65536000)
  · exact entry_24 l24 h24
  have l25 : ((192885643:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h24)
  by_cases h25 : x≤((385772063:ℝ)/131072000)
  · exact entry_25 l25 h25
  have l26 : ((385772063:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h25)
  by_cases h26 : x≤((385780351:ℝ)/131072000)
  · exact entry_26 l26 h26
  have l27 : ((385780351:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h26)
  by_cases h27 : x≤((24111709:ℝ)/8192000)
  · exact entry_27 l27 h27
  have l28 : ((24111709:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h27)
  by_cases h28 : x≤((753499:ℝ)/256000)
  · exact entry_28 l28 h28
  have l29 : ((753499:ℝ)/256000)≤x := le_of_lt (lt_of_not_ge h28)
  by_cases h29 : x≤((96449167:ℝ)/32768000)
  · exact entry_29 l29 h29
  have l30 : ((96449167:ℝ)/32768000)≤x := le_of_lt (lt_of_not_ge h29)
  by_cases h30 : x≤((12056243:ℝ)/4096000)
  · exact entry_30 l30 h30
  have l31 : ((12056243:ℝ)/4096000)≤x := le_of_lt (lt_of_not_ge h30)
  by_cases h31 : x≤((96455901:ℝ)/32768000)
  · exact entry_31 l31 h31
  have l32 : ((96455901:ℝ)/32768000)≤x := le_of_lt (lt_of_not_ge h31)
  by_cases h32 : x≤((48228339:ℝ)/16384000)
  · exact entry_32 l32 h32
  have l33 : ((48228339:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h32)
  by_cases h33 : x≤((6029287:ℝ)/2048000)
  · exact entry_33 l33 h33
  have l34 : ((6029287:ℝ)/2048000)≤x := le_of_lt (lt_of_not_ge h33)
  by_cases h34 : x≤((1206479:ℝ)/409600)
  · exact entry_34 l34 h34
  have l35 : ((1206479:ℝ)/409600)≤x := le_of_lt (lt_of_not_ge h34)
  by_cases h35 : x≤((12065049:ℝ)/4096000)
  · exact entry_35 l35 h35
  have l36 : ((12065049:ℝ)/4096000)≤x := le_of_lt (lt_of_not_ge h35)
  by_cases h36 : x≤((603369:ℝ)/204800)
  · exact entry_36 l36 h36
  have l37 : ((603369:ℝ)/204800)≤x := le_of_lt (lt_of_not_ge h36)
  by_cases h37 : x≤((3021507:ℝ)/1024000)
  · exact entry_37 l37 h37
  have l38 : ((3021507:ℝ)/1024000)≤x := le_of_lt (lt_of_not_ge h37)
  by_cases h38 : x≤((189087:ℝ)/64000)
  · exact entry_38 l38 h38
  have l39 : ((189087:ℝ)/64000)≤x := le_of_lt (lt_of_not_ge h38)
  by_cases h39 : x≤((1519171:ℝ)/512000)
  · exact entry_39 l39 h39
  have l40 : ((1519171:ℝ)/512000)≤x := le_of_lt (lt_of_not_ge h39)
  by_cases h40 : x≤((151943:ℝ)/51200)
  · exact entry_40 l40 h40
  have l41 : ((151943:ℝ)/51200)≤x := le_of_lt (lt_of_not_ge h40)
  by_cases h41 : x≤((305181:ℝ)/102400)
  · exact entry_41 l41 h41
  have l42 : ((305181:ℝ)/102400)≤x := le_of_lt (lt_of_not_ge h41)
  by_cases h42 : x≤((381541:ℝ)/128000)
  · exact entry_42 l42 h42
  have l43 : ((381541:ℝ)/128000)≤x := le_of_lt (lt_of_not_ge h42)
  by_cases h43 : x≤((12210089:ℝ)/4096000)
  · exact entry_43 l43 h43
  have l44 : ((12210089:ℝ)/4096000)≤x := le_of_lt (lt_of_not_ge h43)
  by_cases h44 : x≤((4884191:ℝ)/1638400)
  · exact entry_44 l44 h44
  have l45 : ((4884191:ℝ)/1638400)≤x := le_of_lt (lt_of_not_ge h44)
  by_cases h45 : x≤((9768641:ℝ)/3276800)
  · exact entry_45 l45 h45
  have l46 : ((9768641:ℝ)/3276800)≤x := le_of_lt (lt_of_not_ge h45)
  by_cases h46 : x≤((97686669:ℝ)/32768000)
  · exact entry_46 l46 h46
  have l47 : ((97686669:ℝ)/32768000)≤x := le_of_lt (lt_of_not_ge h46)
  by_cases h47 : x≤((390747971:ℝ)/131072000)
  · exact entry_47 l47 h47
  have l48 : ((390747971:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h47)
  by_cases h48 : x≤((3125986617:ℝ)/1048576000)
  · exact entry_48 l48 h48
  have l49 : ((3125986617:ℝ)/1048576000)≤x := le_of_lt (lt_of_not_ge h48)
  by_cases h49 : x≤((781496719:ℝ)/262144000)
  · exact entry_49 l49 h49
  have l50 : ((781496719:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h49)
  by_cases h50 : x≤((390750561:ℝ)/131072000)
  · exact entry_50 l50 h50
  have l51 : ((390750561:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h50)
  by_cases h51 : x≤((24421991:ℝ)/8192000)
  · exact entry_51 l51 h51
  have l52 : ((24421991:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h51)
  by_cases h52 : x≤((390753151:ℝ)/131072000)
  · exact entry_52 l52 h52
  have l53 : ((390753151:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h52)
  by_cases h53 : x≤((390755223:ℝ)/131072000)
  · exact entry_53 l53 h53
  have l54 : ((390755223:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h53)
  by_cases h54 : x≤((156302141:ℝ)/52428800)
  · exact entry_54 l54 h54
  have l55 : ((156302141:ℝ)/52428800)≤x := le_of_lt (lt_of_not_ge h54)
  by_cases h55 : x≤((6252085899:ℝ)/2097152000)
  · exact entry_55 l55 h55
  have l56 : ((6252085899:ℝ)/2097152000)≤x := le_of_lt (lt_of_not_ge h55)
  by_cases h56 : x≤((6252086417:ℝ)/2097152000)
  · exact entry_56 l56 h56
  have l57 : ((6252086417:ℝ)/2097152000)≤x := le_of_lt (lt_of_not_ge h56)
  by_cases h57 : x≤((5001669289:ℝ)/1677721600)
  · exact entry_57 l57 h57
  have l58 : ((5001669289:ℝ)/1677721600)≤x := le_of_lt (lt_of_not_ge h57)
  by_cases h58 : x≤((1563021669:ℝ)/524288000)
  · exact entry_58 l58 h58
  have l59 : ((1563021669:ℝ)/524288000)≤x := le_of_lt (lt_of_not_ge h58)
  by_cases h59 : x≤((195377741:ℝ)/65536000)
  · exact entry_59 l59 h59
  have l60 : ((195377741:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h59)
  by_cases h60 : x≤((3126049813:ℝ)/1048576000)
  · exact entry_60 l60 h60
  have l61 : ((3126049813:ℝ)/1048576000)≤x := le_of_lt (lt_of_not_ge h60)
  by_cases h61 : x≤((390756259:ℝ)/131072000)
  · exact entry_61 l61 h61
  have l62 : ((390756259:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h61)
  by_cases h62 : x≤((3126050331:ℝ)/1048576000)
  · exact entry_62 l62 h62
  have l63 : ((3126050331:ℝ)/1048576000)≤x := le_of_lt (lt_of_not_ge h62)
  by_cases h63 : x≤((97689259:ℝ)/32768000)
  · exact entry_63 l63 h63
  have l64 : ((97689259:ℝ)/32768000)≤x := le_of_lt (lt_of_not_ge h63)
  by_cases h64 : x≤((195378777:ℝ)/65536000)
  · exact entry_64 l64 h64
  have l65 : ((195378777:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h64)
  by_cases h65 : x≤((390757813:ℝ)/131072000)
  · exact entry_65 l65 h65
  have l66 : ((390757813:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h65)
  by_cases h66 : x≤((156303177:ℝ)/52428800)
  · exact entry_66 l66 h66
  have l67 : ((156303177:ℝ)/52428800)≤x := le_of_lt (lt_of_not_ge h66)
  by_cases h67 : x≤((24422509:ℝ)/8192000)
  · exact entry_67 l67 h67
  have l68 : ((24422509:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h67)
  by_cases h68 : x≤((390760403:ℝ)/131072000)
  · exact entry_68 l68 h68
  have l69 : ((390760403:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h68)
  by_cases h69 : x≤((195380849:ℝ)/65536000)
  · exact entry_69 l69 h69
  have l70 : ((195380849:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h69)
  by_cases h70 : x≤((24423027:ℝ)/8192000)
  · exact entry_70 l70 h70
  have l71 : ((24423027:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h70)
  by_cases h71 : x≤((9769677:ℝ)/3276800)
  · exact entry_71 l71 h71
  have l72 : ((9769677:ℝ)/3276800)≤x := le_of_lt (lt_of_not_ge h71)
  by_cases h72 : x≤((12212161:ℝ)/4096000)
  · exact entry_72 l72 h72
  have l73 : ((12212161:ℝ)/4096000)≤x := le_of_lt (lt_of_not_ge h72)
  by_cases h73 : x≤((24425099:ℝ)/8192000)
  · exact entry_73 l73 h73
  have l74 : ((24425099:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h73)
  by_cases h74 : x≤((3053623:ℝ)/1024000)
  · exact entry_74 l74 h74
  have l75 : ((3053623:ℝ)/1024000)≤x := le_of_lt (lt_of_not_ge h74)
  by_cases h75 : x≤((48858227:ℝ)/16384000)
  · exact entry_75 l75 h75
  have l76 : ((48858227:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h75)
  by_cases h76 : x≤((24432351:ℝ)/8192000)
  · exact entry_76 l76 h76
  have l77 : ((24432351:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h76)
  by_cases h77 : x≤((763859:ℝ)/256000)
  · exact entry_77 l77 h77
  have l78 : ((763859:ℝ)/256000)≤x := le_of_lt (lt_of_not_ge h77)
  by_cases h78 : x≤((6111131:ℝ)/2048000)
  · exact entry_78 l78 h78
  have l79 : ((6111131:ℝ)/2048000)≤x := le_of_lt (lt_of_not_ge h78)
  by_cases h79 : x≤((6113721:ℝ)/2048000)
  · exact entry_79 l79 h79
  have l80 : ((6113721:ℝ)/2048000)≤x := le_of_lt (lt_of_not_ge h79)
  by_cases h80 : x≤((1530567:ℝ)/512000)
  · exact entry_80 l80 h80
  have l81 : ((1530567:ℝ)/512000)≤x := le_of_lt (lt_of_not_ge h80)
  by_cases h81 : x≤((2448959:ℝ)/819200)
  · exact entry_81 l81 h81
  have l82 : ((2448959:ℝ)/819200)≤x := le_of_lt (lt_of_not_ge h81)
  by_cases h82 : x≤((6122527:ℝ)/2048000)
  · exact entry_82 l82 h82
  have l83 : ((6122527:ℝ)/2048000)≤x := le_of_lt (lt_of_not_ge h82)
  by_cases h83 : x≤((3061393:ℝ)/1024000)
  · exact entry_83 l83 h83
  have l84 : ((3061393:ℝ)/1024000)≤x := le_of_lt (lt_of_not_ge h83)
  by_cases h84 : x≤((3065537:ℝ)/1024000)
  · exact entry_84 l84 h84
  have l85 : ((3065537:ℝ)/1024000)≤x := le_of_lt (lt_of_not_ge h84)
  by_cases h85 : x≤((12262407:ℝ)/4096000)
  · exact entry_85 l85 h85
  have l86 : ((12262407:ℝ)/4096000)≤x := le_of_lt (lt_of_not_ge h85)
  by_cases h86 : x≤((19619903:ℝ)/6553600)
  · exact entry_86 l86 h86
  have l87 : ((19619903:ℝ)/6553600)≤x := le_of_lt (lt_of_not_ge h86)
  by_cases h87 : x≤((49049887:ℝ)/16384000)
  · exact entry_87 l87 h87
  have l88 : ((49049887:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h87)
  by_cases h88 : x≤((784801041:ℝ)/262144000)
  · exact entry_88 l88 h88
  have l89 : ((784801041:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h88)
  by_cases h89 : x≤((7848013:ℝ)/2621440)
  · exact entry_89 l89 h89
  have l90 : ((7848013:ℝ)/2621440)≤x := le_of_lt (lt_of_not_ge h89)
  by_cases h90 : x≤((784801559:ℝ)/262144000)
  · exact entry_90 l90 h90
  have l91 : ((784801559:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h90)
  by_cases h91 : x≤((6278412731:ℝ)/2097152000)
  · exact entry_91 l91 h91
  have l92 : ((6278412731:ℝ)/2097152000)≤x := le_of_lt (lt_of_not_ge h91)
  by_cases h92 : x≤((784802077:ℝ)/262144000)
  · exact entry_92 l92 h92
  have l93 : ((784802077:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h92)
  by_cases h93 : x≤((24525073:ℝ)/8192000)
  · exact entry_93 l93 h93
  have l94 : ((24525073:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h93)
  by_cases h94 : x≤((156960519:ℝ)/52428800)
  · exact entry_94 l94 h94
  have l95 : ((156960519:ℝ)/52428800)≤x := le_of_lt (lt_of_not_ge h94)
  by_cases h95 : x≤((1255684929:ℝ)/419430400)
  · exact entry_95 l95 h95
  have l96 : ((1255684929:ℝ)/419430400)≤x := le_of_lt (lt_of_not_ge h95)
  by_cases h96 : x≤((50227398973:ℝ)/16777216000)
  · exact entry_96 l96 h96
  have l97 : ((50227398973:ℝ)/16777216000)≤x := le_of_lt (lt_of_not_ge h96)
  by_cases h97 : x≤((12556850067:ℝ)/4194304000)
  · exact entry_97 l97 h97
  have l98 : ((12556850067:ℝ)/4194304000)≤x := le_of_lt (lt_of_not_ge h97)
  by_cases h98 : x≤((50227410369:ℝ)/16777216000)
  · exact entry_98 l98 h98
  have l99 : ((50227410369:ℝ)/16777216000)≤x := le_of_lt (lt_of_not_ge h98)
  by_cases h99 : x≤((25113705573:ℝ)/8388608000)
  · exact entry_99 l99 h99
  have l100 : ((25113705573:ℝ)/8388608000)≤x := le_of_lt (lt_of_not_ge h99)
  by_cases h100 : x≤((25113710753:ℝ)/8388608000)
  · exact entry_100 l100 h100
  have l101 : ((25113710753:ℝ)/8388608000)≤x := le_of_lt (lt_of_not_ge h100)
  by_cases h101 : x≤((1569607003:ℝ)/524288000)
  · exact entry_101 l101 h101
  have l102 : ((1569607003:ℝ)/524288000)≤x := le_of_lt (lt_of_not_ge h101)
  by_cases h102 : x≤((784803631:ℝ)/262144000)
  · exact entry_102 l102 h102
  have l103 : ((784803631:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h102)
  by_cases h103 : x≤((6278432933:ℝ)/2097152000)
  · exact entry_103 l103 h103
  have l104 : ((6278432933:ℝ)/2097152000)≤x := le_of_lt (lt_of_not_ge h103)
  by_cases h104 : x≤((784804149:ℝ)/262144000)
  · exact entry_104 l104 h104
  have l105 : ((784804149:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h104)
  by_cases h105 : x≤((3139217891:ℝ)/1048576000)
  · exact entry_105 l105 h105
  have l106 : ((3139217891:ℝ)/1048576000)≤x := le_of_lt (lt_of_not_ge h105)
  by_cases h106 : x≤((313922333:ℝ)/104857600)
  · exact entry_106 l106 h106
  have l107 : ((313922333:ℝ)/104857600)≤x := le_of_lt (lt_of_not_ge h106)
  by_cases h107 : x≤((392405053:ℝ)/131072000)
  · exact entry_107 l107 h107
  have l108 : ((392405053:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h107)
  by_cases h108 : x≤((156962073:ℝ)/52428800)
  · exact entry_108 l108 h108
  have l109 : ((156962073:ℝ)/52428800)≤x := le_of_lt (lt_of_not_ge h108)
  by_cases h109 : x≤((49050923:ℝ)/16384000)
  · exact entry_109 l109 h109
  have l110 : ((49050923:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h109)
  by_cases h110 : x≤((196206541:ℝ)/65536000)
  · exact entry_110 l110 h110
  have l111 : ((196206541:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h110)
  by_cases h111 : x≤((490517:ℝ)/163840)
  · exact entry_111 l111 h111
  have l112 : ((490517:ℝ)/163840)≤x := le_of_lt (lt_of_not_ge h111)
  by_cases h112 : x≤((49052477:ℝ)/16384000)
  · exact entry_112 l112 h112
  have l113 : ((49052477:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h112)
  by_cases h113 : x≤((784879:ℝ)/262144)
  · exact entry_113 l113 h113
  have l114 : ((784879:ℝ)/262144)≤x := le_of_lt (lt_of_not_ge h113)
  by_cases h114 : x≤((196220009:ℝ)/65536000)
  · exact entry_114 l114 h114
  have l115 : ((196220009:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h114)
  by_cases h115 : x≤((49055067:ℝ)/16384000)
  · exact entry_115 l115 h115
  have l116 : ((49055067:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h115)
  by_cases h116 : x≤((24528699:ℝ)/8192000)
  · exact entry_116 l116 h116
  have l117 : ((24528699:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h116)
  by_cases h117 : x≤((19623011:ℝ)/6553600)
  · exact entry_117 l117 h117
  have l118 : ((19623011:ℝ)/6553600)≤x := le_of_lt (lt_of_not_ge h117)
  by_cases h118 : x≤((49064909:ℝ)/16384000)
  · exact entry_118 l118 h118
  have l119 : ((49064909:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h118)
  by_cases h119 : x≤((3066573:ℝ)/1024000)
  · exact entry_119 l119 h119
  have l120 : ((3066573:ℝ)/1024000)≤x := le_of_lt (lt_of_not_ge h119)
  by_cases h120 : x≤((2453621:ℝ)/819200)
  · exact entry_120 l120 h120
  have l121 : ((2453621:ℝ)/819200)≤x := le_of_lt (lt_of_not_ge h120)
  by_cases h121 : x≤((49072679:ℝ)/16384000)
  · exact entry_121 l121 h121
  have l122 : ((49072679:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h121)
  by_cases h122 : x≤((24536469:ℝ)/8192000)
  · exact entry_122 l122 h122
  have l123 : ((24536469:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h122)
  by_cases h123 : x≤((1534193:ℝ)/512000)
  · exact entry_123 l123 h123
  have l124 : ((1534193:ℝ)/512000)≤x := le_of_lt (lt_of_not_ge h123)
  by_cases h124 : x≤((12273803:ℝ)/4096000)
  · exact entry_124 l124 h124
  have l125 : ((12273803:ℝ)/4096000)≤x := le_of_lt (lt_of_not_ge h124)
  by_cases h125 : x≤((98190683:ℝ)/32768000)
  · exact entry_125 l125 h125
  have l126 : ((98190683:ℝ)/32768000)≤x := le_of_lt (lt_of_not_ge h125)
  by_cases h126 : x≤((1571053:ℝ)/524288)
  · exact entry_126 l126 h126
  have l127 : ((1571053:ℝ)/524288)≤x := le_of_lt (lt_of_not_ge h126)
  by_cases h127 : x≤((49095471:ℝ)/16384000)
  · exact entry_127 l127 h127
  have l128 : ((49095471:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h127)
  by_cases h128 : x≤((4909573:ℝ)/1638400)
  · exact entry_128 l128 h128
  have l129 : ((4909573:ℝ)/1638400)≤x := le_of_lt (lt_of_not_ge h128)
  by_cases h129 : x≤((6139621:ℝ)/2048000)
  · exact entry_129 l129 h129
  have l130 : ((6139621:ℝ)/2048000)≤x := le_of_lt (lt_of_not_ge h129)
  by_cases h130 : x≤((12279501:ℝ)/4096000)
  · exact entry_130 l130 h130
  have l131 : ((12279501:ℝ)/4096000)≤x := le_of_lt (lt_of_not_ge h130)
  by_cases h131 : x≤((7858891:ℝ)/2621440)
  · exact entry_131 l131 h131
  have l132 : ((7858891:ℝ)/2621440)≤x := le_of_lt (lt_of_not_ge h131)
  by_cases h132 : x≤((392944809:ℝ)/131072000)
  · exact entry_132 l132 h132
  have l133 : ((392944809:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h132)
  by_cases h133 : x≤((157178079:ℝ)/52428800)
  · exact entry_133 l133 h133
  have l134 : ((157178079:ℝ)/52428800)≤x := le_of_lt (lt_of_not_ge h133)
  by_cases h134 : x≤((3143562357:ℝ)/1048576000)
  · exact entry_134 l134 h134
  have l135 : ((3143562357:ℝ)/1048576000)≤x := le_of_lt (lt_of_not_ge h134)
  by_cases h135 : x≤((6287126527:ℝ)/2097152000)
  · exact entry_135 l135 h135
  have l136 : ((6287126527:ℝ)/2097152000)≤x := le_of_lt (lt_of_not_ge h135)
  by_cases h136 : x≤((3143563393:ℝ)/1048576000)
  · exact entry_136 l136 h136
  have l137 : ((3143563393:ℝ)/1048576000)≤x := le_of_lt (lt_of_not_ge h136)
  by_cases h137 : x≤((100594032979:ℝ)/33554432000)
  · exact entry_137 l137 h137
  have l138 : ((100594032979:ℝ)/33554432000)≤x := le_of_lt (lt_of_not_ge h137)
  by_cases h138 : x≤((50297016619:ℝ)/16777216000)
  · exact entry_138 l138 h138
  have l139 : ((50297016619:ℝ)/16777216000)≤x := le_of_lt (lt_of_not_ge h138)
  by_cases h139 : x≤((25148508439:ℝ)/8388608000)
  · exact entry_139 l139 h139
  have l140 : ((25148508439:ℝ)/8388608000)≤x := le_of_lt (lt_of_not_ge h139)
  by_cases h140 : x≤((25148509993:ℝ)/8388608000)
  · exact entry_140 l140 h140
  have l141 : ((25148509993:ℝ)/8388608000)≤x := le_of_lt (lt_of_not_ge h140)
  by_cases h141 : x≤((10059404049:ℝ)/3355443200)
  · exact entry_141 l141 h141
  have l142 : ((10059404049:ℝ)/3355443200)≤x := le_of_lt (lt_of_not_ge h141)
  by_cases h142 : x≤((3143563911:ℝ)/1048576000)
  · exact entry_142 l142 h142
  have l143 : ((3143563911:ℝ)/1048576000)≤x := le_of_lt (lt_of_not_ge h142)
  by_cases h143 : x≤((12574255903:ℝ)/4194304000)
  · exact entry_143 l143 h143
  have l144 : ((12574255903:ℝ)/4194304000)≤x := le_of_lt (lt_of_not_ge h143)
  by_cases h144 : x≤((50297023871:ℝ)/16777216000)
  · exact entry_144 l144 h144
  have l145 : ((50297023871:ℝ)/16777216000)≤x := le_of_lt (lt_of_not_ge h144)
  by_cases h145 : x≤((100594054217:ℝ)/33554432000)
  · exact entry_145 l145 h145
  have l146 : ((100594054217:ℝ)/33554432000)≤x := le_of_lt (lt_of_not_ge h145)
  by_cases h146 : x≤((20118810947:ℝ)/6710886400)
  · exact entry_146 l146 h146
  have l147 : ((20118810947:ℝ)/6710886400)≤x := le_of_lt (lt_of_not_ge h146)
  by_cases h147 : x≤((50297027497:ℝ)/16777216000)
  · exact entry_147 l147 h147
  have l148 : ((50297027497:ℝ)/16777216000)≤x := le_of_lt (lt_of_not_ge h147)
  by_cases h148 : x≤((50297028533:ℝ)/16777216000)
  · exact entry_148 l148 h148
  have l149 : ((50297028533:ℝ)/16777216000)≤x := le_of_lt (lt_of_not_ge h148)
  by_cases h149 : x≤((4023762293:ℝ)/1342177280)
  · exact entry_149 l149 h149
  have l150 : ((4023762293:ℝ)/1342177280)≤x := le_of_lt (lt_of_not_ge h149)
  by_cases h150 : x≤((201188119053:ℝ)/67108864000)
  · exact entry_150 l150 h150
  have l151 : ((201188119053:ℝ)/67108864000)≤x := le_of_lt (lt_of_not_ge h150)
  by_cases h151 : x≤((12574257457:ℝ)/4194304000)
  · exact entry_151 l151 h151
  have l152 : ((12574257457:ℝ)/4194304000)≤x := le_of_lt (lt_of_not_ge h151)
  by_cases h152 : x≤((40237624743:ℝ)/13421772800)
  · exact entry_152 l152 h152
  have l153 : ((40237624743:ℝ)/13421772800)≤x := le_of_lt (lt_of_not_ge h152)
  by_cases h153 : x≤((100594061987:ℝ)/33554432000)
  · exact entry_153 l153 h153
  have l154 : ((100594061987:ℝ)/33554432000)≤x := le_of_lt (lt_of_not_ge h153)
  by_cases h154 : x≤((50297034231:ℝ)/16777216000)
  · exact entry_154 l154 h154
  have l155 : ((50297034231:ℝ)/16777216000)≤x := le_of_lt (lt_of_not_ge h154)
  by_cases h155 : x≤((5029703449:ℝ)/1677721600)
  · exact entry_155 l155 h155
  have l156 : ((5029703449:ℝ)/1677721600)≤x := le_of_lt (lt_of_not_ge h155)
  by_cases h156 : x≤((1257425927:ℝ)/419430400)
  · exact entry_156 l156 h156
  have l157 : ((1257425927:ℝ)/419430400)≤x := le_of_lt (lt_of_not_ge h156)
  by_cases h157 : x≤((12574261601:ℝ)/4194304000)
  · exact entry_157 l157 h157
  have l158 : ((12574261601:ℝ)/4194304000)≤x := le_of_lt (lt_of_not_ge h157)
  by_cases h158 : x≤((1571783639:ℝ)/524288000)
  · exact entry_158 l158 h158
  have l159 : ((1571783639:ℝ)/524288000)≤x := le_of_lt (lt_of_not_ge h158)
  by_cases h159 : x≤((1257426963:ℝ)/419430400)
  · exact entry_159 l159 h159
  have l160 : ((1257426963:ℝ)/419430400)≤x := le_of_lt (lt_of_not_ge h159)
  by_cases h160 : x≤((49118263:ℝ)/16384000)
  · exact entry_160 l160 h160
  have l161 : ((49118263:ℝ)/16384000)≤x := le_of_lt (lt_of_not_ge h160)
  by_cases h161 : x≤((785893503:ℝ)/262144000)
  · exact entry_161 l161 h161
  have l162 : ((785893503:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h161)
  by_cases h162 : x≤((392946881:ℝ)/131072000)
  · exact entry_162 l162 h162
  have l163 : ((392946881:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h162)
  by_cases h163 : x≤((785895057:ℝ)/262144000)
  · exact entry_163 l163 h163
  have l164 : ((785895057:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h163)
  by_cases h164 : x≤((785899201:ℝ)/262144000)
  · exact entry_164 l164 h164
  have l165 : ((785899201:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h164)
  by_cases h165 : x≤((1571799179:ℝ)/524288000)
  · exact entry_165 l165 h165
  have l166 : ((1571799179:ℝ)/524288000)≤x := le_of_lt (lt_of_not_ge h165)
  by_cases h166 : x≤((785903863:ℝ)/262144000)
  · exact entry_166 l166 h166
  have l167 : ((785903863:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h166)
  by_cases h167 : x≤((314361597:ℝ)/104857600)
  · exact entry_167 l167 h167
  have l168 : ((314361597:ℝ)/104857600)≤x := le_of_lt (lt_of_not_ge h167)
  by_cases h168 : x≤((392952061:ℝ)/131072000)
  · exact entry_168 l168 h168
  have l169 : ((392952061:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h168)
  by_cases h169 : x≤((392958277:ℝ)/131072000)
  · exact entry_169 l169 h169
  have l170 : ((392958277:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h169)
  by_cases h170 : x≤((1571834403:ℝ)/524288000)
  · exact entry_170 l170 h170
  have l171 : ((1571834403:ℝ)/524288000)≤x := le_of_lt (lt_of_not_ge h170)
  by_cases h171 : x≤((78591759:ℝ)/26214400)
  · exact entry_171 l171 h171
  have l172 : ((78591759:ℝ)/26214400)≤x := le_of_lt (lt_of_not_ge h171)
  by_cases h172 : x≤((392965011:ℝ)/131072000)
  · exact entry_172 l172 h172
  have l173 : ((392965011:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h172)
  by_cases h173 : x≤((39296527:ℝ)/13107200)
  · exact entry_173 l173 h173
  have l174 : ((39296527:ℝ)/13107200)≤x := le_of_lt (lt_of_not_ge h173)
  by_cases h174 : x≤((785930799:ℝ)/262144000)
  · exact entry_174 l174 h174
  have l175 : ((785930799:ℝ)/262144000)≤x := le_of_lt (lt_of_not_ge h174)
  by_cases h175 : x≤((98241447:ℝ)/32768000)
  · exact entry_175 l175 h175
  have l176 : ((98241447:ℝ)/32768000)≤x := le_of_lt (lt_of_not_ge h175)
  by_cases h176 : x≤((196492477:ℝ)/65536000)
  · exact entry_176 l176 h176
  have l177 : ((196492477:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h176)
  by_cases h177 : x≤((392985213:ℝ)/131072000)
  · exact entry_177 l177 h177
  have l178 : ((392985213:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h177)
  by_cases h178 : x≤((39298599:ℝ)/13107200)
  · exact entry_178 l178 h178
  have l179 : ((39298599:ℝ)/13107200)≤x := le_of_lt (lt_of_not_ge h178)
  by_cases h179 : x≤((98251289:ℝ)/32768000)
  · exact entry_179 l179 h179
  have l180 : ((98251289:ℝ)/32768000)≤x := le_of_lt (lt_of_not_ge h179)
  by_cases h180 : x≤((78601083:ℝ)/26214400)
  · exact entry_180 l180 h180
  have l181 : ((78601083:ℝ)/26214400)≤x := le_of_lt (lt_of_not_ge h180)
  by_cases h181 : x≤((196502837:ℝ)/65536000)
  · exact entry_181 l181 h181
  have l182 : ((196502837:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h181)
  by_cases h182 : x≤((24562887:ℝ)/8192000)
  · exact entry_182 l182 h182
  have l183 : ((24562887:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h182)
  by_cases h183 : x≤((24566513:ℝ)/8192000)
  · exact entry_183 l183 h183
  have l184 : ((24566513:ℝ)/8192000)≤x := le_of_lt (lt_of_not_ge h183)
  by_cases h184 : x≤((98266311:ℝ)/32768000)
  · exact entry_184 l184 h184
  have l185 : ((98266311:ℝ)/32768000)≤x := le_of_lt (lt_of_not_ge h184)
  by_cases h185 : x≤((393065503:ℝ)/131072000)
  · exact entry_185 l185 h185
  have l186 : ((393065503:ℝ)/131072000)≤x := le_of_lt (lt_of_not_ge h185)
  by_cases h186 : x≤((157226253:ℝ)/52428800)
  · exact entry_186 l186 h186
  have l187 : ((157226253:ℝ)/52428800)≤x := le_of_lt (lt_of_not_ge h186)
  by_cases h187 : x≤((196532881:ℝ)/65536000)
  · exact entry_187 l187 h187
  have l188 : ((196532881:ℝ)/65536000)≤x := le_of_lt (lt_of_not_ge h187)
  by_cases h188 : x≤((9826657:ℝ)/3276800)
  · exact entry_188 l188 h188
  have l189 : ((9826657:ℝ)/3276800)≤x := le_of_lt (lt_of_not_ge h188)
  by_cases h189 : x≤((6141693:ℝ)/2048000)
  · exact entry_189 l189 h189
  have l190 : ((6141693:ℝ)/2048000)≤x := le_of_lt (lt_of_not_ge h189)
  exact entry_190 l190 hu

end
end ArithmeticTopology.HeightSixAnalyticEntry
#print axioms ArithmeticTopology.HeightSixAnalyticEntry.entry
