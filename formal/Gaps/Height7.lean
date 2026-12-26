import Gaps.LeastZero

/-!
# The data of height 7

All numbers in this file were found by a search outside of Lean; Lean only verifies them. The point `l` is
smaller than the least double zero `min 𝒟_7` by less than `10⁻101`.
-/

set_option exponentiation.threshold 2000

set_option Elab.async false

namespace Pronic.Gaps.Height7

/-- The first 178 digits of the first tip: its coefficients are `7 - d`. -/
def ps : List ℕ := [13, 1, 0, 0, 2, 0, 1, 0, 2, 2, 1, 1, 2, 2, 0, 2, 0, 2, 0, 2, 2, 1, 2, 0, 2, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0,
  0, 1, 2, 1, 3, 0, 2, 0, 2, 3, 0, 1, 0, 1, 0, 0, 2, 1, 0, 2, 1, 1, 2, 2, 2, 1, 2, 2, 0, 0, 1, 2, 2, 0, 0,
  2, 3, 0, 2, 1, 1, 1, 0, 3, 1, 2, 2, 2, 0, 2, 2, 1, 0, 2, 0, 1, 1, 2, 2, 2, 0, 1, 1, 1, 1, 2, 2, 2, 0, 1,
  1, 2, 0, 0, 2, 3, 0, 0, 1, 3, 0, 1, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 0, 2, 0, 2, 3, 1, 2, 1, 2, 0, 0, 3, 0,
  0, 2, 1, 2, 2, 0, 0, 0, 0, 3, 0, 2, 2, 1, 3, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 3, 1, 1, 1, 0, 1, 0, 1,
  0, 0, 0]

/-! The patterns; the first digit is lowered. They are divided into groups, to keep the computations small. -/

def pats1 : List (List ℕ) := [[1, 0]]

def pats2 : List (List ℕ) := [[2, 0]]

def pats3 : List (List ℕ) := [[3, 0]]

def pats4 : List (List ℕ) := [[1, 1, 0], [2, 1, 0], [3, 1, 0]]

def pats5 : List (List ℕ) := [[1, 1, 1, 1, 1], [1, 1, 1, 1, 2], [1, 1, 1, 1, 3], [1, 1, 1, 2, 3], [1, 1, 2, 1, 1], [1, 1, 2, 1, 2], [1,
  1, 2, 1, 3], [1, 1, 2, 2, 3], [1, 1, 3, 1, 1], [1, 1, 3, 1, 2], [1, 1, 3, 1, 3]]

def pats6 : List (List ℕ) := [[1, 2, 1, 1, 3], [2, 1, 1, 1, 1], [2, 1, 1, 1, 2], [2, 1, 1, 1, 3], [2, 1, 1, 2, 3], [2, 1, 2, 1, 1], [2,
  1, 2, 1, 2], [2, 1, 2, 1, 3], [2, 1, 2, 2, 3], [2, 1, 3, 1, 1]]

def pats7 : List (List ℕ) := [[2, 1, 3, 1, 2], [2, 1, 3, 1, 3], [2, 2, 1, 1, 3], [3, 1, 1, 1, 1], [3, 1, 1, 1, 2], [3, 1, 1, 1, 3], [3,
  1, 1, 2, 3], [3, 1, 2, 1, 1], [3, 1, 2, 1, 2], [3, 1, 2, 1, 3], [3, 1, 2, 2, 3]]

def pats : List (List ℕ) := pats1 ++ pats2 ++ pats3 ++ pats4 ++ pats5 ++ pats6 ++ pats7

/-- Fixed-point numbers for the second derivative, on `[α, τ]`. -/
def numK : Num where
  U := 2 ^ 80
  B := 14
  t1 := 342763128429292191072653
  t2 := 342763128429292191085469
  b1 := 4263882302709209556353136
  b2 := 4263882302709209556512564
  Lo := [(1, 1)]
  Up := [(1, 2650433661236067164007077)]
  Θ := 0
  Q := 1
  e := 0
  Y := 9348081577289598313051034

/-- Fixed-point numbers for the patterns, on `[l, r']`. -/
def num : Num where
  U := 2 ^ 100
  B := 14
  t1 := 359413190155873488552643512897
  t2 := 359413190155873488552643512898
  b1 := 4471004649445612119849540160927
  b2 := 4471004649445612119849540160941
  Lo := [(1, 1), (2, 5031784662182228839737009180573), (3, 11490216207414650132563397664175), (4,
    18353140684193576311354469273278)]
  Up := [(1, 2779181126764270362414934489071), (2, 787972927722751724202751535291), (3,
    223411611731425539079947884540), (4, 63343227286604239921827359291), (5, 17959516123566000233126907831),
    (7, 1443721823109059980795805274)]
  Θ := 1267651867878829629726104702080
  Q := 1769295984402044765219554061895
  e := 2
  Y := 9802173987988017840364126623423

/-- Fixed-point numbers at the point `l`. -/
def numS : Num where
  U := 2 ^ 430
  B := 14
  t1 := 786126760665008774357985809659107487509432806984065503431960255921553943870289834020816639329285055637765605742034383616615448554
  t2 := 786126760665008774357985809659107487509432806984065503431960255921553943870289834020816639329285055637765605742034383616615448555
  b1 := 9779208160008131262204894956770162177572253195673409726396994684470859524646489403468038786451011278056724902912482394031340522983
  b2 := 9779208160008131262204894956770162177572253195673409726396994684470859524646489403468038786451011278056724902912482394031340522996
  Lo := [(1, 1), (2,
    11005774649310122841011801335227504825132059297776917048047443582901755214184057676291432950609990778928718480388481370632616279771),
    (3,
    25131983727581203974679846910214823029044531687778525371253770611524421636610743639017259427726566491357729695151851715356519357255),
    (4,
    40142920263546983148568986693969043721529122229325904200700417854072772634326072588770850416334221533053278351188498195769622015676)]
  Up := [(1,
    6078765933818418089771238239809975336259796330051206217073829930797165226149873226534893465244093163806281256577947478184740468768),
    (2,
    1723494357270980578524343054969042202076631595794718637966587323995885764362123548299860247844153236530378586535022527890305888856),
    (3,
    488657209684501359933692109887922446673879953762922334018228162915517510817002156499220556950798242754768650866986551687158106659),
    (4,
    138547519792720181564135373573705179843246463276896536310189215760833832560523751726345377548522578245696156472226711173209905398),
    (5,
    39281964658021922752403393272606668164114341144441107541417529928161796485512754912258854773737550880373312208130732707880488914),
    (7,
    3157781603980342776926253492184056920817040363353248444136234924640027917214564726501088434727406080212560585865435081470608942)]
  Θ := 0
  Q := 1
  e := 0
  Y := 21439812159675978442029934759878413295575020362084610844228516120500199902121680581061359633254023870010902407009353799111791328450

/-- Fixed-point numbers for the second derivative, on `[l - ζ, l]`. -/
def numB : Num where
  U := 2 ^ 80
  B := 14
  t1 := 342642235847330728161329
  t2 := 342763128429292191078800
  b1 := 4263882302709209556436096
  b2 := 4265386704930609898762713
  Lo := [(1, 1)]
  Up := [(1, 2650433661236067163863126)]
  Θ := 0
  Q := 1
  e := 0
  Y := 9348081577289598312725201

/-- Fixed-point numbers for the cover of the parameters below `l - ζ`. -/
def numT : Num where
  U := 2 ^ 60
  B := 14
  t1 := 326884392194072905
  t2 := 326884392194072906
  b1 := 4066355040272912551
  b2 := 4066355040272912564
  Lo := [(1, 1), (2, 4576381490717020685), (3, 10450290762869053786), (4, 16692084213167232827)]
  Up := [(1, 2527650510059420751), (2, 716657202904345221), (3, 203191677184282108), (4, 57610329610364935), (5,
    16334084760788757), (7, 1313057348951644)]
  Θ := 0
  Q := 1
  e := 0
  Y := 8915025307931516965

/-- The cover: there is no double zero between consecutive points. -/
def tiles : List ℕ := [316870655640583670, 319181517922158109, 320465330300810575, 321535173949687630, 322426710323751842,
  323169657302138686, 323788779784127722, 324152969479415390, 324474313328198627, 324757852018301483,
  325008033215451061, 325161205376971211, 325363933237806704, 325542810762073316, 325700643871720326,
  325839908380232394, 325962788828919512, 326071212754231676, 326166880923624761, 326251294014265719,
  326302975498331611, 326350438085739063, 326394026176215295, 326434056055224079, 326470818189007656,
  326504579332278288, 326535584463853358, 326564058564279443, 326590208248344215, 326614223264322067,
  326636277870832339, 326656532101300956, 326675132925200706, 326692215314496395, 326707903223033252,
  326722310485975264, 326735541645819969, 326747692710983473, 326758851852460161, 326769100043612221]

/-- The parameters of the separation check. -/
def par : Par where
  F := 2
  J := 8
  nb := 1
  D0 := 126765060022822940149670320537
  mlo := 1266382949628001172095206502170
  mhi := 1521180720273875281796043846452
  Lmin := 911440781564096939676129604665
  Lmax := 1645410479096241763142720760578
  Dm := 3
  Ym := 7849784795327788196631148807279

theorem cost_ok : num.costAll 2 par.D0 6 1 20 = true := by decide +kernel

theorem sep1 : Num.SepPats num par pats1 :=
  Num.sepPats_of_all (f := 2) (by decide +kernel)

theorem sep2 : Num.SepPats num par pats2 :=
  Num.sepPats_of_all (f := 2) (by decide +kernel)

theorem sep3 : Num.SepPats num par pats3 :=
  Num.sepPats_of_all (f := 2) (by decide +kernel)

theorem sep4 : Num.SepPats num par pats4 :=
  Num.sepPats_of_all (f := 1) (by decide +kernel)

theorem sep5 : Num.SepPats num par pats5 :=
  Num.sepPats_of_all (f := 2) (by decide +kernel)

theorem sep6 : Num.SepPats num par pats6 :=
  Num.sepPats_of_all (f := 2) (by decide +kernel)

theorem sep7 : Num.SepPats num par pats7 :=
  Num.sepPats_of_all (f := 2) (by decide +kernel)

theorem land1_1 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 1 [1, 2, 1,
    0] :=
  Num.land_of_landT (exc := []) (f := 18)
    (by decide +kernel) (by simp)

theorem land1_2 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 1 [0, 0] :=
  Num.land_of_landT (exc := []) (f := 21)
    (by decide +kernel) (by simp)

theorem land1_3 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 1 [1, 0] :=
  Num.land_of_landT (exc := [[1, 2, 1, 0]]) (f := 20)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land1_1, List.forall_mem_nil _⟩)

theorem land1_4 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 1 [0] :=
  Num.land_of_landT (exc := [[0, 0], [1, 0]]) (f := 8)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land1_2, List.forall_mem_cons.2 ⟨land1_3, List.forall_mem_nil _⟩⟩)

theorem land1 : Num.LandPats num pats1 (pats.map List.reverse) 2 1140885540205406461347032884838 25 :=
  List.forall_mem_cons.2 ⟨⟨1, _, rfl, land1_4⟩, List.forall_mem_nil _⟩

theorem land2_1 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 2 [1, 2, 1,
    0] :=
  Num.land_of_landT (exc := []) (f := 18)
    (by decide +kernel) (by simp)

theorem land2_2 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 2 [0, 0] :=
  Num.land_of_landT (exc := []) (f := 21)
    (by decide +kernel) (by simp)

theorem land2_3 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 2 [1, 0] :=
  Num.land_of_landT (exc := [[1, 2, 1, 0]]) (f := 20)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land2_1, List.forall_mem_nil _⟩)

theorem land2_4 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 2 [0] :=
  Num.land_of_landT (exc := [[0, 0], [1, 0]]) (f := 8)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land2_2, List.forall_mem_cons.2 ⟨land2_3, List.forall_mem_nil _⟩⟩)

theorem land2 : Num.LandPats num pats2 (pats.map List.reverse) 2 1140885540205406461347032884838 25 :=
  List.forall_mem_cons.2 ⟨⟨2, _, rfl, land2_4⟩, List.forall_mem_nil _⟩

theorem land3_1 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 3 [1, 2, 1,
    0] :=
  Num.land_of_landT (exc := []) (f := 18)
    (by decide +kernel) (by simp)

theorem land3_2 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 3 [0, 0] :=
  Num.land_of_landT (exc := []) (f := 21)
    (by decide +kernel) (by simp)

theorem land3_3 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 3 [1, 0] :=
  Num.land_of_landT (exc := [[1, 2, 1, 0]]) (f := 20)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land3_1, List.forall_mem_nil _⟩)

theorem land3_4 : Num.Land num (pats.map List.reverse) 2 1140885540205406461347032884838 25 3 [0] :=
  Num.land_of_landT (exc := [[0, 0], [1, 0]]) (f := 8)
    (by decide +kernel) (List.forall_mem_cons.2 ⟨land3_2, List.forall_mem_cons.2 ⟨land3_3, List.forall_mem_nil _⟩⟩)

theorem land3 : Num.LandPats num pats3 (pats.map List.reverse) 2 1140885540205406461347032884838 25 :=
  List.forall_mem_cons.2 ⟨⟨3, _, rfl, land3_4⟩, List.forall_mem_nil _⟩

theorem land4 : Num.LandPats num pats4 (pats.map List.reverse) 2 1140885540205406461347032884838 25 :=
  Num.landPats_of_all (f := 2) (by decide +kernel)

theorem land5 : Num.LandPats num pats5 (pats.map List.reverse) 2 1140885540205406461347032884838 25 :=
  Num.landPats_of_all (f := 5) (by decide +kernel)

theorem land6 : Num.LandPats num pats6 (pats.map List.reverse) 2 1140885540205406461347032884838 25 :=
  Num.landPats_of_all (f := 5) (by decide +kernel)

theorem land7 : Num.LandPats num pats7 (pats.map List.reverse) 2 1140885540205406461347032884838 25 :=
  Num.landPats_of_all (f := 5) (by decide +kernel)

theorem sep_ok : Num.SepPats num par pats := (((((sep1.append sep2).append sep3).append sep4).append sep5).append sep6).append sep7

theorem land_ok : Num.LandPats num pats (pats.map List.reverse) 2 1140885540205406461347032884838 25 :=
  (((((land1.append land2).append land3).append land4).append land5).append land6).append land7

/-- The complete data of height 7. -/
noncomputable def checks : Checks 7 where
  ps := ps
  n₀ := 178
  pats := pats
  rps := pats.map List.reverse
  Nk := numK
  Nc := num
  Ns := numS
  par := par
  Z := 26094721690641567018127501
  m0n := 9936409
  m1n := 9936412
  md := 1000000
  Fc := 2
  cmax := 6
  fc := 1
  mc := 20
  lev := 2
  lim := 1140885540205406461347032884838
  Fl := 25
  Fr := 0
  Fd := 4
  Fp := 8
  A1 := 10453192807049595035707762444177302683094049091392518888747822675466138645791529300303207490109104931199701786177106732292499587656
  A2 := 10453192807049595035707762444177302683094049091392518888747822675466138645791529300303207490109104931199701786177106732292499587657
  B1 := 10719906079837989221014967379939206647787510181042305422114258060250099951060840290530679816627011297291421555717259196520633311299
  B2 := 10719906079837989221014967379939206647787510181042305422114258060250099951060840290530679816627012572719480851292094602591158017119
  a1 := 10453192807049595035707762444177302683094049091392518888747822675466138645791529300303207490109104931199701786177106732292499587656
  a2 := 10453192807049595035707762444177302683094049091392518888747822675466138645791529300303207490109104931199701786177106732292499587657
  b1 := 10719906079837989221014967379939206647787510181042305422114258060250099951060840290530679816627011935005451203504676899555895664209
  b2 := 10719906079837989221014967379939206647787510181042305422114258060250099951060840290530679816627011935005451203504676899555895664210
  w1n := 2704623863652013131482187398926524208111056540495152253750755252528178962702748614920925857527798677989803202053788670756703006885
  w2n := 2704623863652013131482187398926958603394310996432033602820306649587929032698234423958928866885942640567599958423872525053183261551
  y1n := 3239241332077190498341630666539738872430077101031315425435261826559852158514565724423734967884083114408287367388609540211657499779
  y2n := 3239241332077190498341630666616690983228541265490275896152073933209146871176264209727719692515694388684197155312052698282695159976
  Xa := 2704623863652013131482187398923751538416935725635573839566612168824742525627372798345755377947184056681997576430748696350598867306
  Yb := 3239241332077190498341630666619463652922662080349854310336217016912583308251640026302890172096309009992002780935092672688799299555
  MU := 7132742084575006841488717852822959408865253588658785843607200623171743829758592396217717981616038517665578503382767577996672411958
  Xc := 1236540389726160749625328453260
  Xd := 1236540389726160749625328453263
  ps₀ := ps.take 4
  ps₁ := ps.drop 4
  Nb := numB
  Zb := 26094721690641567017017039
  m0b := 5551
  m1b := 10305
  mdb := 1000
  c1 := 10453188925312023266566959034397444882776864280380613362604617436794725785321698372427335234144936385404292449829411386327499027092
  c2 := 10453196688787166804848565853957160483411233902404424414891027914137551506261360228179079746073273476995111122524802078257500148221
  d1 := 10709092668030918043062611564621048621344108076448339737471093189885702927960398350600823916443205790650871377781927425625762664993
  d2 := 10730719491645060398967323195257364674230912285636271106757422930614496974161282230460535716810818079360031029227426373486028663425
  Fb := 0
  gb := 2406533992087518112772336912066698400151418070541820796700275525425379528040731575049719544467012221762020034461886325738151754
  Cb := 3410383723768602277281449446495992955226817602712254387459689884155984208600919516339168519508091681059791189482526393349638214124
  Nt := numT
  Ft := 5
  s₀ := 316237012960213120
  tiles := tiles
  α := 0.2835270145347340092852
  τ := 0.2835270145347340092958
  T := 0.2836
  ρ := 0.000000000000000000005
  σ := 0.0000000000000000005
  err := 0.000000000000000000000000000001
  l := 0.28352701453473400929028400990975188546120316209364636147451397074993151540575479746194217028814653472
  r := 0.28352701453473400929028400990975188546120316209364636147451397074993151540575479746194217028814654072
  r' := 0.28352701453473400929028400990975188546120316209364636147451397074993151540575479746194217028814654922
  δ := 0.0000001
  θ := 1.000001
  ν₁ := 0.0005
  ν₂ := 0.1999
  Φ := 0.0135
  η := 1.01
  κ := 0.000000001
  ε₁ := 0.00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023
  ε₂ := 0.0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049
  ζ := 0.0001
  e₁ := 0.0039
  e₂ := 0.0000014
  N := 33
  J := 5
  hH := by norm_num
  hn := by decide +kernel
  hn1 := by norm_num
  hrps := rfl
  hlev := by norm_num
  kB := rfl
  cB := rfl
  sB := rfl
  bB := rfl
  tB := rfl
  ccost := cost_ok
  csep := sep_ok
  cland := land_ok
  hps := by decide +kernel
  hpats := by decide +kernel
  kv := by decide +kernel
  kk := by decide +kernel
  cv := by decide +kernel
  sv := by decide +kernel
  srun := by decide +kernel
  sstate := by decide +kernel
  sleft := by decide +kernel
  sright := by decide +kernel
  spat := by decide +kernel
  hps₀ := by decide +kernel
  bv := by decide +kernel
  bk := by decide +kernel
  brun := by decide +kernel
  blow := by decide +kernel
  tcov := by decide +kernel
  tne := by decide +kernel
  ts := by decide +kernel
  hα0 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hατ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hτ1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  kt1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  kt2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hm0 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hτT := by norm_num [XM, numK, num, numS, numB, numT, par]
  hTn := by norm_num [XM, numK, num, numS, numB, numT, par]
  herr := by norm_num [XM, numK, num, numS, numB, numT, par]
  hρ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hρ1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hρ2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hov := by norm_num [XM, numK, num, numS, numB, numT, par]
  hl := by norm_num [XM, numK, num, numS, numB, numT, par]
  hr := by norm_num [XM, numK, num, numS, numB, numT, par]
  hrr := by norm_num [XM, numK, num, numS, numB, numT, par]
  hσ1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hδ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hδ1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hδ2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hδ3 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hN := by norm_num [XM, numK, num, numS, numB, numT, par]
  hDN := by norm_num [XM, numK, num, numS, numB, numT, par]
  hθ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hθ1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hsmall := by norm_num [XM, numK, num, numS, numB, numT, par]
  herr0 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hLe := by norm_num [XM, numK, num, numS, numB, numT, par]
  hν := by norm_num [XM, numK, num, numS, numB, numT, par]
  hν1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hν2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hΦ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hΦ1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hΦ0 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hκ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hη := by norm_num [XM, numK, num, numS, numB, numT, par]
  hη0 := by norm_num [XM, numK, num, numS, numB, numT, par]
  ct1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  ct2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  cθ := by norm_num [XM, numK, num, numS, numB, numT, par]
  cε := by norm_num [XM, numK, num, numS, numB, numT, par]
  hlr := by norm_num [XM, numK, num, numS, numB, numT, par]
  st1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  st2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hA1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hA2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hB1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hB2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  ha1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  ha2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hb1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hb2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hXa := by norm_num [XM, numK, num, numS, numB, numT, par]
  hYb := by norm_num [XM, numK, num, numS, numB, numT, par]
  hXc := by norm_num [XM, numK, num, numS, numB, numT, par]
  hXd := by norm_num [XM, numK, num, numS, numB, numT, par]
  hε₁ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hε₂ := by norm_num [XM, numK, num, numS, numB, numT, par]
  i1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  i2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  i3 := by norm_num [XM, numK, num, numS, numB, numT, par]
  i4 := by norm_num [XM, numK, num, numS, numB, numT, par]
  i5 := by norm_num [XM, numK, num, numS, numB, numT, par]
  i6 := by norm_num [XM, numK, num, numS, numB, numT, par]
  bt1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  bt2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hζ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hlζ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hc1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hc2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hd1 := by norm_num [XM, numK, num, numS, numB, numT, par]
  hd2 := by norm_num [XM, numK, num, numS, numB, numT, par]
  he₁ := by norm_num [XM, numK, num, numS, numB, numT, par]
  he₂ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hnζ := by norm_num [XM, numK, num, numS, numB, numT, par]
  hgb := by norm_num [XM, numK, num, numS, numB, numT, par]
  hm0b := by norm_num [XM, numK, num, numS, numB, numT, par]
  hmρ := by norm_num [XM, numK, num, numS, numB, numT, par]
  tU := by norm_num [XM, numK, num, numS, numB, numT, par]
  ts' := by norm_num [XM, numK, num, numS, numB, numT, par]
  tend := by
    have h : tiles.getLast?.getD 0 = 326769100043612221 := by decide +kernel
    rw [h]; norm_num [numT]

/-- At height 7 the real double zeros, their complement and the diagonal set have infinitely many
components. -/
theorem split : Spec.RealTracesSplit 7 := checks.split

/-- **Theorem E at height 7**: the gaps next to the least double zero. -/
theorem gaps : Spec.GapsNearMin 7 (1 / 10 ^ 87) := checks.gaps (by
  change (0.28352701453473400929028400990975188546120316209364636147451397074993151540575479746194217028814654922 : ℝ) - 0.28352701453473400929028400990975188546120316209364636147451397074993151540575479746194217028814653472 < _
  norm_num)

end Pronic.Gaps.Height7
