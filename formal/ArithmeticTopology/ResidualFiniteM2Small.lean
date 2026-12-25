import ArithmeticTopology.IntegerTraceChecker

namespace ArithmeticTopology.ResidualFinite
open IntegerTraceChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def cells_q4_m2 : List Cell := [
  ⟨7912,7915,2048,[7, -10, -6]⟩,
  ⟨7915,7927,2048,[7, -10, -6, -6]⟩,
  ⟨31708,31723,8192,[7, -10, -6, -6, -7]⟩,
  ⟨31723,31726,8192,[7, -10, -6, -6, -7, -7]⟩,
  ⟨63452,63455,16384,[7, -10, -5, -12, -4, 8]⟩,
  ⟨1015280,1015301,262144,[7, -10, -5, -12, -4, 9, 5]⟩,
  ⟨2030602,2030617,524288,[7, -10, -5, -12, -4, 9, 6, 5]⟩,
  ⟨2030617,2030848,524288,[7, -10, -5, -12, -4, 9]⟩,
  ⟨31732,31741,8192,[7, -10, -5, -12, -4]⟩,
  ⟨31741,31744,8192,[7, -10, -5, -12, -4, 12]⟩,
  ⟨507904,507913,131072,[7, -10, -6, -5, -12, -8]⟩,
  ⟨507913,508000,131072,[7, -10, -5, -12, -3]⟩,
  ⟨15875,15878,4096,[7, -10, -6, -5]⟩,
  ⟨7939,7960,2048,[7, -10, -5]⟩
]
private theorem accepted_q4_m2 : cells_q4_m2.all (check 12) = true := by decide +kernel

theorem cover_q4_m2 {x : ℝ}
    (hl : (989/256:ℝ) ≤ x) (hr : x ≤ (995/256:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 12) := by
  exact checked_cover 12 (989/256) (995/256) (by norm_num) cells_q4_m2
    (by decide +kernel) accepted_q4_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q5_m2 : List Cell := [
  ⟨156608,156743,32000,[9, -17, -12, -12]⟩,
  ⟨313486,313537,64000,[9, -17, -12, -12, -13]⟩,
  ⟨627074,627077,128000,[9, -17, -12, -12, -13, -15]⟩,
  ⟨627077,627092,128000,[9, -17, -12, -12, -13, -14]⟩,
  ⟨313546,313555,64000,[9, -17, -11, -20, -5, 14]⟩,
  ⟨313555,313606,64000,[9, -17, -11, -20, -5]⟩,
  ⟨156803,156812,32000,[9, -17, -11, -20]⟩,
  ⟨39203,39206,8000,[9, -17, -12, -11]⟩,
  ⟨19603,19624,4000,[9, -17, -11]⟩
]
private theorem accepted_q5_m2 : cells_q5_m2.all (check 20) = true := by decide +kernel

theorem cover_q5_m2 {x : ℝ}
    (hl : (2447/500:ℝ) ≤ x) (hr : x ≤ (2453/500:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 20) := by
  exact checked_cover 20 (2447/500) (2453/500) (by norm_num) cells_q5_m2
    (by decide +kernel) accepted_q5_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q6_m2 : List Cell := [
  ⟨13624,13629,2304,[11, -26, -20, -20]⟩,
  ⟨436128,436163,73728,[11, -26, -20, -20, -22]⟩,
  ⟨436163,436164,73728,[11, -26, -19, -30, -7, 26]⟩,
  ⟨36347,36349,6144,[11, -26, -20, -20, -21]⟩,
  ⟨218094,218095,36864,[11, -26, -20, -20, -21, -25]⟩,
  ⟨218095,218097,36864,[11, -26, -20, -20, -21, -24]⟩,
  ⟨145398,145399,24576,[11, -26, -19, -30, -6, 21]⟩,
  ⟨145399,145408,24576,[11, -26, -19, -30, -6]⟩,
  ⟨3408,3409,576,[11, -26, -19, -30]⟩,
  ⟨3409,3410,576,[11, -26, -19]⟩
]
private theorem accepted_q6_m2 : cells_q6_m2.all (check 30) = true := by decide +kernel

theorem cover_q6_m2 {x : ℝ}
    (hl : (1703/288:ℝ) ≤ x) (hr : x ≤ (1705/288:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 30) := by
  exact checked_cover 30 (1703/288) (1705/288) (by norm_num) cells_q6_m2
    (by decide +kernel) accepted_q6_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q7_m2 : List Cell := [
  ⟨152048,152081,21952,[13, -37, -30, -30]⟩,
  ⟨608324,608345,87808,[13, -37, -30, -30, -32]⟩,
  ⟨1216690,1216693,175616,[13, -37, -30, -30, -32, -30]⟩,
  ⟨4866772,4866781,702464,[13, -37, -29, -42, -8, 36]⟩,
  ⟨4866781,4866784,702464,[13, -37, -29, -42, -8, 37, 29]⟩,
  ⟨608348,608351,87808,[13, -37, -29, -42, -8, 37]⟩,
  ⟨2433404,2433449,351232,[13, -37, -29, -42, -8]⟩,
  ⟨2433449,2433455,351232,[13, -37, -29, -42, -7, 29]⟩,
  ⟨4866910,4866913,702464,[13, -37, -29, -42, -7, 29, 42]⟩,
  ⟨9733826,9733829,1404928,[13, -37, -29, -42, -7, 30, 29]⟩,
  ⟨9733829,9733832,1404928,[13, -37, -29, -42, -7, 30, 30]⟩,
  ⟨1216729,1216732,175616,[13, -37, -29, -42, -7, 30]⟩,
  ⟨304183,304192,43904,[13, -37, -29, -42, -7]⟩,
  ⟨19012,19015,2744,[13, -37, -29, -42]⟩,
  ⟨19015,19018,2744,[13, -37, -29]⟩
]
private theorem accepted_q7_m2 : cells_q7_m2.all (check 42) = true := by decide +kernel

theorem cover_q7_m2 {x : ℝ}
    (hl : (9503/1372:ℝ) ≤ x) (hr : x ≤ (9509/1372:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 42) := by
  exact checked_cover 42 (9503/1372) (9509/1372) (by norm_num) cells_q7_m2
    (by decide +kernel) accepted_q7_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q8_m2 : List Cell := [
  ⟨520096,520165,65536,[15, -50, -42, -42]⟩,
  ⟨2080660,2080699,262144,[15, -50, -42, -42, -44]⟩,
  ⟨2080699,2080702,262144,[15, -50, -42, -42, -44, -44]⟩,
  ⟨33291232,33291259,4194304,[15, -50, -41, -56, -9, 47]⟩,
  ⟨33291259,33291268,4194304,[15, -50, -41, -56, -9, 48, 41]⟩,
  ⟨8322817,8322832,1048576,[15, -50, -41, -56, -9, 48]⟩,
  ⟨1040354,1040369,131072,[15, -50, -41, -56, -9]⟩,
  ⟨1040369,1040384,131072,[15, -50, -41, -56, -8]⟩,
  ⟨32512,32515,4096,[15, -50, -41, -56]⟩,
  ⟨32515,32518,4096,[15, -50, -41]⟩
]
private theorem accepted_q8_m2 : cells_q8_m2.all (check 56) = true := by decide +kernel

theorem cover_q8_m2 {x : ℝ}
    (hl : (16253/2048:ℝ) ≤ x) (hr : x ≤ (16259/2048:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 56) := by
  exact checked_cover 56 (16253/2048) (16259/2048) (by norm_num) cells_q8_m2
    (by decide +kernel) accepted_q8_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q9_m2 : List Cell := [
  ⟨34772,34775,3888,[17, -65, -56, -56]⟩,
  ⟨556400,556401,62208,[17, -65, -56, -56, -59]⟩,
  ⟨370934,370937,41472,[17, -65, -56, -56, -58]⟩,
  ⟨1112811,1112812,124416,[17, -65, -56, -56, -58, -61]⟩,
  ⟨1112812,1112813,124416,[17, -65, -56, -56, -58, -60]⟩,
  ⟨2225626,2225627,248832,[17, -65, -55, -72, -10, 60]⟩,
  ⟨2225627,2225648,248832,[17, -65, -55, -72, -10]⟩,
  ⟨139103,139104,15552,[17, -65, -55, -72, -9]⟩,
  ⟨17388,17389,1944,[17, -65, -55, -72]⟩,
  ⟨17389,17390,1944,[17, -65, -55]⟩
]
private theorem accepted_q9_m2 : cells_q9_m2.all (check 72) = true := by decide +kernel

theorem cover_q9_m2 {x : ℝ}
    (hl : (8693/972:ℝ) ≤ x) (hr : x ≤ (8695/972:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 72) := by
  exact checked_cover 72 (8693/972) (8695/972) (by norm_num) cells_q9_m2
    (by decide +kernel) accepted_q9_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q10_m2 : List Cell := [
  ⟨159188,159197,16000,[19, -82, -72, -72]⟩,
  ⟨10188608,10188641,1024000,[19, -82, -72, -72, -75]⟩,
  ⟨10188641,10188686,1024000,[19, -82, -72, -72, -74]⟩,
  ⟨5094343,5094346,512000,[19, -82, -72, -72, -74, -80]⟩,
  ⟨10188692,10188695,1024000,[19, -82, -72, -72, -74, -79]⟩,
  ⟨20377390,20377399,2048000,[19, -82, -71, -90, -11, 74]⟩,
  ⟨20377399,20377504,2048000,[19, -82, -71, -90, -11]⟩,
  ⟨636797,636824,64000,[19, -82, -71, -90]⟩,
  ⟨79603,79606,8000,[19, -82, -71]⟩
]
private theorem accepted_q10_m2 : cells_q10_m2.all (check 90) = true := by decide +kernel

theorem cover_q10_m2 {x : ℝ}
    (hl : (39797/4000:ℝ) ≤ x) (hr : x ≤ (39803/4000:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 90) := by
  exact checked_cover 90 (39797/4000) (39803/4000) (by norm_num) cells_q10_m2
    (by decide +kernel) accepted_q10_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q11_m2 : List Cell := [
  ⟨233276,233285,21296,[21, -101, -90, -90]⟩,
  ⟨933140,933143,85184,[21, -101, -90, -90, -93]⟩,
  ⟨14930288,14930291,1362944,[21, -101, -90, -90, -93, -90]⟩,
  ⟨7644308992,7644310033,697827328,[21, -101, -89, -110, -13, 100]⟩,
  ⟨7644310033,7644310048,697827328,[21, -101, -90, -90, -92, -110, -11]⟩,
  ⟨238884689,238884752,21807104,[21, -101, -89, -110, -13, 101]⟩,
  ⟨14930297,14930333,1362944,[21, -101, -89, -110, -13]⟩,
  ⟨14930333,14930336,1362944,[21, -101, -89, -110, -12, 89]⟩,
  ⟨119442688,119442691,10903552,[21, -101, -89, -110, -12, 90, 89]⟩,
  ⟨119442691,119442736,10903552,[21, -101, -89, -110, -12, 90]⟩,
  ⟨7465171,7465192,681472,[21, -101, -89, -110, -12]⟩,
  ⟨933149,933176,85184,[21, -101, -89, -110]⟩,
  ⟨116647,116650,10648,[21, -101, -89]⟩
]
private theorem accepted_q11_m2 : cells_q11_m2.all (check 110) = true := by decide +kernel

theorem cover_q11_m2 {x : ℝ}
    (hl : (58319/5324:ℝ) ≤ x) (hr : x ≤ (58325/5324:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 110) := by
  exact checked_cover 110 (58319/5324) (58325/5324) (by norm_num) cells_q11_m2
    (by decide +kernel) accepted_q11_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q12_m2 : List Cell := [
  ⟨110204,110207,9216,[23, -122, -110, -110]⟩,
  ⟨440828,440829,36864,[23, -122, -110, -110, -113]⟩,
  ⟨881658,881659,73728,[23, -121, -132, -11, 118]⟩,
  ⟨1763318,1763321,147456,[23, -122, -109, -132, -14]⟩,
  ⟨1763321,1763324,147456,[23, -122, -109, -132, -13]⟩,
  ⟨440831,440846,36864,[23, -122, -109, -132]⟩,
  ⟨220423,220424,18432,[23, -121, -132]⟩
]
private theorem accepted_q12_m2 : cells_q12_m2.all (check 132) = true := by decide +kernel

theorem cover_q12_m2 {x : ℝ}
    (hl : (27551/2304:ℝ) ≤ x) (hr : x ≤ (27553/2304:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 132) := by
  exact checked_cover 132 (27551/2304) (27553/2304) (by norm_num) cells_q12_m2
    (by decide +kernel) accepted_q12_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q13_m2 : List Cell := [
  ⟨455612,455621,35152,[25, -145, -132, -132]⟩,
  ⟨3644968,3644971,281216,[25, -145, -132, -132, -136]⟩,
  ⟨29159768,29159813,2249728,[25, -145, -132, -132, -135]⟩,
  ⟨58319626,58319629,4499456,[25, -145, -132, -132, -135, -139]⟩,
  ⟨58319629,58319632,4499456,[25, -145, -132, -132, -135, -138]⟩,
  ⟨116639264,116639279,8998912,[25, -145, -131, -156, -15, 138]⟩,
  ⟨116639279,116639456,8998912,[25, -145, -131, -156, -15]⟩,
  ⟨3644983,3644986,281216,[25, -145, -131, -156, -14]⟩,
  ⟨1822493,1822538,140608,[25, -145, -131, -156]⟩,
  ⟨911269,911272,70304,[25, -144, -156]⟩
]
private theorem accepted_q13_m2 : cells_q13_m2.all (check 156) = true := by decide +kernel

theorem cover_q13_m2 {x : ℝ}
    (hl : (113903/8788:ℝ) ≤ x) (hr : x ≤ (113909/8788:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 156) := by
  exact checked_cover 156 (113903/8788) (113909/8788) (by norm_num) cells_q13_m2
    (by decide +kernel) accepted_q13_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q14_m2 : List Cell := [
  ⟨613076,613085,43904,[27, -170, -156, -156]⟩,
  ⟨19618720,19618741,1404928,[27, -170, -156, -156, -160]⟩,
  ⟨19618741,19618759,1404928,[27, -170, -156, -156, -159]⟩,
  ⟨156950072,156950075,11239424,[27, -170, -156, -156, -159, -167]⟩,
  ⟨156950075,156950084,11239424,[27, -170, -156, -156, -159, -166]⟩,
  ⟨156950084,156950093,11239424,[27, -170, -155, -182, -16, 159]⟩,
  ⟨156950093,156950240,11239424,[27, -170, -155, -182, -16]⟩,
  ⟨4904695,4904788,351232,[27, -170, -155, -182]⟩,
  ⟨1226197,1226200,87808,[27, -169, -182]⟩
]
private theorem accepted_q14_m2 : cells_q14_m2.all (check 182) = true := by decide +kernel

theorem cover_q14_m2 {x : ℝ}
    (hl : (153269/10976:ℝ) ≤ x) (hr : x ≤ (153275/10976:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 182) := by
  exact checked_cover 182 (153269/10976) (153275/10976) (by norm_num) cells_q14_m2
    (by decide +kernel) accepted_q14_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q15_m2 : List Cell := [
  ⟨269396,269399,18000,[29, -197, -182, -182]⟩,
  ⟨34483072,34483107,2304000,[29, -197, -182, -182, -186]⟩,
  ⟨34483107,34483109,2304000,[29, -197, -182, -182, -186, -182]⟩,
  ⟨137932436,137932437,9216000,[29, -197, -181, -210, -18, 196]⟩,
  ⟨137932437,137932438,9216000,[29, -197, -181, -210, -18, 197]⟩,
  ⟨68966219,68966220,4608000,[29, -197, -182, -182, -185, -210]⟩,
  ⟨34483110,34483129,2304000,[29, -197, -182, -182, -185]⟩,
  ⟨34483129,34483200,2304000,[29, -196, -210, -14]⟩,
  ⟨67350,67351,4500,[29, -197, -181, -210]⟩
]
private theorem accepted_q15_m2 : cells_q15_m2.all (check 210) = true := by decide +kernel

theorem cover_q15_m2 {x : ℝ}
    (hl : (67349/4500:ℝ) ≤ x) (hr : x ≤ (67351/4500:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 210) := by
  exact checked_cover 210 (67349/4500) (67351/4500) (by norm_num) cells_q15_m2
    (by decide +kernel) accepted_q15_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q16_m2 : List Cell := [
  ⟨8372128,8372203,524288,[31, -226, -210, -210]⟩,
  ⟨133955248,133955323,8388608,[31, -226, -210, -210, -214]⟩,
  ⟨133955323,133955326,8388608,[31, -226, -210, -210, -214, -214]⟩,
  ⟨4286570432,4286570489,268435456,[31, -226, -209, -240, -19, 221]⟩,
  ⟨4286570489,4286570624,268435456,[31, -226, -209, -240, -19, 222]⟩,
  ⟨33488833,33488848,2097152,[31, -226, -209, -240, -19]⟩,
  ⟨4186106,4186109,262144,[31, -226, -209, -240, -18]⟩,
  ⟨4186109,4186160,262144,[31, -226, -209, -240]⟩
]
private theorem accepted_q16_m2 : cells_q16_m2.all (check 240) = true := by decide +kernel

theorem cover_q16_m2 {x : ℝ}
    (hl : (261629/16384:ℝ) ≤ x) (hr : x ≤ (261635/16384:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 240) := by
  exact checked_cover 240 (261629/16384) (261635/16384) (by norm_num) cells_q16_m2
    (by decide +kernel) accepted_q16_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q17_m2 : List Cell := [
  ⟨10672096,10672171,628864,[33, -257, -240, -240]⟩,
  ⟨21344342,21344345,1257728,[33, -257, -240, -240, -245]⟩,
  ⟨85377380,85377413,5030912,[33, -257, -240, -240, -244]⟩,
  ⟨341509652,341509655,20123648,[33, -257, -240, -240, -244, -249]⟩,
  ⟨341509655,341509658,20123648,[33, -257, -240, -240, -244, -248]⟩,
  ⟨341509658,341509667,20123648,[33, -257, -239, -272, -20, 248]⟩,
  ⟨341509667,341509808,20123648,[33, -257, -239, -272, -20]⟩,
  ⟨21344363,21344366,1257728,[33, -257, -239, -272, -19]⟩,
  ⟨10672183,10672288,628864,[33, -257, -239, -272]⟩
]
private theorem accepted_q17_m2 : cells_q17_m2.all (check 272) = true := by decide +kernel

theorem cover_q17_m2 {x : ℝ}
    (hl : (333503/19652:ℝ) ≤ x) (hr : x ≤ (333509/19652:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 272) := by
  exact checked_cover 272 (333503/19652) (333509/19652) (by norm_num) cells_q17_m2
    (by decide +kernel) accepted_q17_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q18_m2 : List Cell := [
  ⟨4472032,4472057,248832,[35, -290, -272, -272]⟩,
  ⟨4472057,4472058,248832,[35, -290, -272, -272, -277]⟩,
  ⟨143105856,143105893,7962624,[35, -290, -272, -272, -276]⟩,
  ⟨286211786,286211787,15925248,[35, -290, -272, -272, -276, -286]⟩,
  ⟨286211787,286211792,15925248,[35, -290, -272, -272, -276, -285]⟩,
  ⟨143105896,143105897,7962624,[35, -290, -271, -306, -21, 276]⟩,
  ⟨143105897,143105952,7962624,[35, -290, -271, -306, -21]⟩,
  ⟨4472061,4472096,248832,[35, -290, -271, -306]⟩
]
private theorem accepted_q18_m2 : cells_q18_m2.all (check 306) = true := by decide +kernel

theorem cover_q18_m2 {x : ℝ}
    (hl : (139751/7776:ℝ) ≤ x) (hr : x ≤ (139753/7776:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 306) := by
  exact checked_cover 306 (139751/7776) (139753/7776) (by norm_num) cells_q18_m2
    (by decide +kernel) accepted_q18_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q19_m2 : List Cell := [
  ⟨16657888,16657963,877952,[37, -325, -306, -306]⟩,
  ⟨266527408,266527471,14047232,[37, -325, -306, -306, -311]⟩,
  ⟨266527471,266527474,14047232,[37, -325, -306, -306, -311, -306]⟩,
  ⟨8528879168,8528879201,449511424,[37, -325, -305, -342, -23, 324]⟩,
  ⟨8528879201,8528879204,449511424,[37, -325, -305, -342, -23, 325]⟩,
  ⟨2132219801,2132219816,112377856,[37, -325, -306, -306, -310, -342]⟩,
  ⟨266527477,266527522,14047232,[37, -325, -306, -306, -310]⟩,
  ⟨1066110088,1066110097,56188928,[37, -325, -305, -342, -23]⟩,
  ⟨8528880776,8528880845,449511424,[37, -325, -305, -342, -22, 305]⟩,
  ⟨8528880845,8528880992,449511424,[37, -325, -305, -342, -22, 306]⟩,
  ⟨266527531,266527600,14047232,[37, -325, -305, -342, -22]⟩,
  ⟨16657975,16658080,877952,[37, -325, -305, -342]⟩
]
private theorem accepted_q19_m2 : cells_q19_m2.all (check 342) = true := by decide +kernel

theorem cover_q19_m2 {x : ℝ}
    (hl : (520559/27436:ℝ) ≤ x) (hr : x ≤ (520565/27436:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 342) := by
  exact checked_cover 342 (520559/27436) (520565/27436) (by norm_num) cells_q19_m2
    (by decide +kernel) accepted_q19_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q20_m2 : List Cell := [
  ⟨20454304,20454379,1024000,[39, -362, -342, -342]⟩,
  ⟨654540128,654540281,32768000,[39, -362, -342, -342, -347]⟩,
  ⟨654540281,654540287,32768000,[39, -362, -342, -342, -347, -347]⟩,
  ⟨2618161148,2618161151,131072000,[39, -362, -341, -380, -24, 356]⟩,
  ⟨2618161151,2618161184,131072000,[39, -362, -341, -380, -24, 357]⟩,
  ⟨81817537,81817540,4096000,[39, -362, -341, -380, -24]⟩,
  ⟨40908770,40908773,2048000,[39, -362, -342, -342, -346]⟩,
  ⟨81817546,81817549,4096000,[39, -362, -341, -380, -24]⟩,
  ⟨81817549,81817564,4096000,[39, -362, -341, -380, -23]⟩,
  ⟨20454391,20454496,1024000,[39, -362, -341, -380]⟩
]
private theorem accepted_q20_m2 : cells_q20_m2.all (check 380) = true := by decide +kernel

theorem cover_q20_m2 {x : ℝ}
    (hl : (639197/32000:ℝ) ≤ x) (hr : x ≤ (639203/32000:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 380) := by
  exact checked_cover 380 (639197/32000) (639203/32000) (by norm_num) cells_q20_m2
    (by decide +kernel) accepted_q20_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q21_m2 : List Cell := [
  ⟨8288416,8288441,395136,[41, -401, -380, -380]⟩,
  ⟨16576882,16576883,790272,[41, -401, -380, -380, -386]⟩,
  ⟨132615064,132615085,6322176,[41, -401, -380, -380, -385]⟩,
  ⟨132615085,132615086,6322176,[41, -401, -380, -380, -385, -391]⟩,
  ⟨265230172,265230173,12644352,[41, -401, -380, -380, -385, -390]⟩,
  ⟨530460346,530460349,25288704,[41, -401, -379, -420, -25, 390]⟩,
  ⟨530460349,530460416,25288704,[41, -401, -379, -420, -25]⟩,
  ⟨8288444,8288445,395136,[41, -401, -379, -420, -24]⟩,
  ⟨8288445,8288480,395136,[41, -401, -379, -420]⟩
]
private theorem accepted_q21_m2 : cells_q21_m2.all (check 420) = true := by decide +kernel

theorem cover_q21_m2 {x : ℝ}
    (hl : (259013/12348:ℝ) ≤ x) (hr : x ≤ (259015/12348:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 420) := by
  exact checked_cover 420 (259013/12348) (259015/12348) (by norm_num) cells_q21_m2
    (by decide +kernel) accepted_q21_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q22_m2 : List Cell := [
  ⟨29953696,29953771,1362944,[43, -442, -420, -420]⟩,
  ⟨29953771,29953774,1362944,[43, -442, -420, -420, -426]⟩,
  ⟨479260384,479260435,21807104,[43, -442, -420, -420, -425]⟩,
  ⟨958520870,958520873,43614208,[43, -442, -420, -420, -425, -437]⟩,
  ⟨958520873,958520876,43614208,[43, -442, -420, -420, -425, -436]⟩,
  ⟨1917041752,1917041761,87228416,[43, -442, -419, -462, -26, 425]⟩,
  ⟨1917041761,1917042016,87228416,[43, -442, -419, -462, -26]⟩,
  ⟨59907563,59907776,2725888,[43, -442, -419, -462]⟩
]
private theorem accepted_q22_m2 : cells_q22_m2.all (check 462) = true := by decide +kernel

theorem cover_q22_m2 {x : ℝ}
    (hl : (936053/42592:ℝ) ≤ x) (hr : x ≤ (936059/42592:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 462) := by
  exact checked_cover 462 (936053/42592) (936059/42592) (by norm_num) cells_q22_m2
    (by decide +kernel) accepted_q22_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

private def cells_q23_m2 : List Cell := [
  ⟨35785696,35785771,1557376,[45, -485, -462, -462]⟩,
  ⟨286286168,286286201,12459008,[45, -485, -462, -462, -468]⟩,
  ⟨1145144804,1145144807,49836032,[45, -485, -462, -462, -468, -462]⟩,
  ⟨9161158456,9161158483,398688256,[45, -485, -461, -506, -28, 484]⟩,
  ⟨9161158483,9161158486,398688256,[45, -485, -461, -506, -28, 485]⟩,
  ⟨4580579243,4580579252,199344128,[45, -485, -462, -462, -467, -506]⟩,
  ⟨1145144813,1145144891,49836032,[45, -485, -462, -462, -467]⟩,
  ⟨2290289782,2290289785,99672064,[45, -485, -461, -506, -28]⟩,
  ⟨36644636560,36644636671,1594753024,[45, -485, -461, -506, -27, 461]⟩,
  ⟨36644636671,36644636800,1594753024,[45, -485, -461, -506, -27, 462]⟩,
  ⟨286286225,286286252,12459008,[45, -485, -461, -506, -27]⟩,
  ⟨71571563,71571776,3114752,[45, -485, -461, -506]⟩
]
private theorem accepted_q23_m2 : cells_q23_m2.all (check 506) = true := by decide +kernel

theorem cover_q23_m2 {x : ℝ}
    (hl : (1118303/48668:ℝ) ≤ x) (hr : x ≤ (1118309/48668:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure 506) := by
  exact checked_cover 506 (1118303/48668) (1118309/48668) (by norm_num) cells_q23_m2
    (by decide +kernel) accepted_q23_m2 (by norm_num at *; assumption) (by norm_num at *; assumption)

end ArithmeticTopology.ResidualFinite
#print axioms ArithmeticTopology.ResidualFinite.cover_q4_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q5_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q6_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q7_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q8_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q9_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q10_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q11_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q12_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q13_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q14_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q15_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q16_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q17_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q18_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q19_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q20_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q21_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q22_m2
#print axioms ArithmeticTopology.ResidualFinite.cover_q23_m2
