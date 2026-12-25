import ArithmeticTopology.CompactEntryChecker

namespace ArithmeticTopology.CompactEntryData
open CompactEntryChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def cells00 : List Cell := [
  ⟨2999/1000,165849991/55296000,[5, -4, -4, -4, -4, -4, -5]⟩,
  ⟨165849991/55296000,746324989/248832000,[5, -4, -4, -4, -4, -4, -5, -2]⟩,
  ⟨746324989/248832000,199020001/66355200,[5, -4, -4, -4, -4, -4, -5, -2, -2]⟩,
  ⟨199020001/66355200,1492650037/497664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2]⟩,
  ⟨1492650037/497664000,31096877/10368000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2]⟩,
  ⟨31096877/10368000,2985300251/995328000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2]⟩,
  ⟨2985300251/995328000,298530031/99532800,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2]⟩,
  ⟨298530031/99532800,746325107/248832000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2]⟩,
  ⟨746325107/248832000,11941201771/3981312000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -3]⟩,
  ⟨11941201771/3981312000,191059228867/63700992000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -3, -2]⟩,
  ⟨191059228867/63700992000,3538133869/1179648000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -3, -2, -3]⟩,
  ⟨3538133869/1179648000,16983042701/5662310400,[5, -4, -4, -4, -4, -4, -5, -1, -6, -3, 6, 6, 6, 6, 6, 5]⟩,
  ⟨16983042701/5662310400,24455581679597/8153726976000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -6]⟩,
  ⟨24455581679597/8153726976000,63686411117/21233664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -5]⟩,
  ⟨63686411117/21233664000,509491289113/169869312000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -5, -3]⟩,
  ⟨509491289113/169869312000,764236933699/254803968000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -5, -3, -2]⟩,
  ⟨764236933699/254803968000,391289311068629/130459631616000,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6, -3, 6, 6, 6, 6, 4, 4]⟩,
  ⟨391289311068629/130459631616000,63686411471/21233664000,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6, -3, 6, 6, 6, 6, 4, 5]⟩,
  ⟨63686411471/21233664000,127372823237/42467328000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -4, -6]⟩,
  ⟨127372823237/42467328000,611389556293/203843174400,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6, -3, 6, 6, 6, 6, 5]⟩,
  ⟨611389556293/203843174400,305694778943/101921587200,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6, -3, 6, 6, 6, 6, 6]⟩,
  ⟨305694778943/101921587200,23882404663/7962624000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -1, -6, -3, 6, 6, 6, 5]⟩,
  ⟨23882404663/7962624000,11941202597/3981312000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -1, -6]⟩,
  ⟨11941202597/3981312000,84915224243/28311552000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -1, -6]⟩,
  ⟨84915224243/28311552000,1492650509/497664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -1, -5]⟩,
  ⟨1492650509/497664000,19105930303/6370099200,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -1, -6]⟩,
  ⟨19105930303/6370099200,1492651099/497664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -1, -5]⟩,
  ⟨1492651099/497664000,382118917049/127401984000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -1, -6]⟩,
  ⟨382118917049/127401984000,3887117/1296000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -1, -5]⟩,
  ⟨3887117/1296000,4776498373/1592524800,[5, -4, -4, -4, -4, -4, -5, -2, -2, -1, -6]⟩,
  ⟨4776498373/1592524800,1492658533/497664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -1, -5]⟩,
  ⟨1492658533/497664000,23882671697/7962624000,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6]⟩,
  ⟨23882671697/7962624000,597070151/199065600,[5, -4, -4, -4, -4, -4, -5, -2, -1, -5]⟩,
  ⟨597070151/199065600,663422561/221184000,[5, -4, -4, -4, -4, -4, -5, -1, -6]⟩,
  ⟨663422561/221184000,186590761/62208000,[5, -4, -4, -4, -4, -4, -5, -1, -5]⟩,
  ⟨186590761/62208000,286618007/95551488,[5, -4, -4, -4, -4, -4, -4, -6]⟩,
  ⟨286618007/95551488,573265201/191102976,[5, -4, -4, -4, -4, -4, -4, -5]⟩,
  ⟨573265201/191102976,191088401/63700992,[5, -4, -4, -4, -4, -4, -4, -5, -2]⟩,
  ⟨191088401/63700992,143316301/47775744,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2]⟩,
  ⟨143316301/47775744,31848067/10616832,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2]⟩,
  ⟨31848067/10616832,71658151/23887872,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2]⟩,
  ⟨71658151/23887872,764353613/254803968,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2]⟩,
  ⟨764353613/254803968,1146530423/382205952,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2]⟩,
  ⟨1146530423/382205952,573265213/191102976,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2]⟩,
  ⟨573265213/191102976,2293060859/764411904,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2]⟩,
  ⟨2293060859/764411904,21232045/7077888,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -3]⟩,
  ⟨21232045/7077888,905900587/301989888,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -3, -2]⟩,
  ⟨905900587/301989888,293511790189/97844723712,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -3, -2, -3]⟩
]

private theorem cells00_cell000_accepted : cellCheck (⟨2999/1000,165849991/55296000,[5, -4, -4, -4, -4, -4, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell001_accepted : cellCheck (⟨165849991/55296000,746324989/248832000,[5, -4, -4, -4, -4, -4, -5, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell002_accepted : cellCheck (⟨746324989/248832000,199020001/66355200,[5, -4, -4, -4, -4, -4, -5, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell003_accepted : cellCheck (⟨199020001/66355200,1492650037/497664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell004_accepted : cellCheck (⟨1492650037/497664000,31096877/10368000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell005_accepted : cellCheck (⟨31096877/10368000,2985300251/995328000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell006_accepted : cellCheck (⟨2985300251/995328000,298530031/99532800,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell007_accepted : cellCheck (⟨298530031/99532800,746325107/248832000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell008_accepted : cellCheck (⟨746325107/248832000,11941201771/3981312000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -3]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell009_accepted : cellCheck (⟨11941201771/3981312000,191059228867/63700992000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -3, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell010_accepted : cellCheck (⟨191059228867/63700992000,3538133869/1179648000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -3, -2, -3]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell011_accepted : cellCheck (⟨3538133869/1179648000,16983042701/5662310400,[5, -4, -4, -4, -4, -4, -5, -1, -6, -3, 6, 6, 6, 6, 6, 5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell012_accepted : cellCheck (⟨16983042701/5662310400,24455581679597/8153726976000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell013_accepted : cellCheck (⟨24455581679597/8153726976000,63686411117/21233664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell014_accepted : cellCheck (⟨63686411117/21233664000,509491289113/169869312000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -5, -3]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell015_accepted : cellCheck (⟨509491289113/169869312000,764236933699/254803968000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -5, -3, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell016_accepted : cellCheck (⟨764236933699/254803968000,391289311068629/130459631616000,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6, -3, 6, 6, 6, 6, 4, 4]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell017_accepted : cellCheck (⟨391289311068629/130459631616000,63686411471/21233664000,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6, -3, 6, 6, 6, 6, 4, 5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell018_accepted : cellCheck (⟨63686411471/21233664000,127372823237/42467328000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -4, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell019_accepted : cellCheck (⟨127372823237/42467328000,611389556293/203843174400,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6, -3, 6, 6, 6, 6, 5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell020_accepted : cellCheck (⟨611389556293/203843174400,305694778943/101921587200,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6, -3, 6, 6, 6, 6, 6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell021_accepted : cellCheck (⟨305694778943/101921587200,23882404663/7962624000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -1, -6, -3, 6, 6, 6, 5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell022_accepted : cellCheck (⟨23882404663/7962624000,11941202597/3981312000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -1, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell023_accepted : cellCheck (⟨11941202597/3981312000,84915224243/28311552000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -1, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell024_accepted : cellCheck (⟨84915224243/28311552000,1492650509/497664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -1, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell025_accepted : cellCheck (⟨1492650509/497664000,19105930303/6370099200,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -1, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell026_accepted : cellCheck (⟨19105930303/6370099200,1492651099/497664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -1, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell027_accepted : cellCheck (⟨1492651099/497664000,382118917049/127401984000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -1, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell028_accepted : cellCheck (⟨382118917049/127401984000,3887117/1296000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -2, -1, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell029_accepted : cellCheck (⟨3887117/1296000,4776498373/1592524800,[5, -4, -4, -4, -4, -4, -5, -2, -2, -1, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell030_accepted : cellCheck (⟨4776498373/1592524800,1492658533/497664000,[5, -4, -4, -4, -4, -4, -5, -2, -2, -1, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell031_accepted : cellCheck (⟨1492658533/497664000,23882671697/7962624000,[5, -4, -4, -4, -4, -4, -5, -2, -1, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell032_accepted : cellCheck (⟨23882671697/7962624000,597070151/199065600,[5, -4, -4, -4, -4, -4, -5, -2, -1, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell033_accepted : cellCheck (⟨597070151/199065600,663422561/221184000,[5, -4, -4, -4, -4, -4, -5, -1, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell034_accepted : cellCheck (⟨663422561/221184000,186590761/62208000,[5, -4, -4, -4, -4, -4, -5, -1, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell035_accepted : cellCheck (⟨186590761/62208000,286618007/95551488,[5, -4, -4, -4, -4, -4, -4, -6]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell036_accepted : cellCheck (⟨286618007/95551488,573265201/191102976,[5, -4, -4, -4, -4, -4, -4, -5]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell037_accepted : cellCheck (⟨573265201/191102976,191088401/63700992,[5, -4, -4, -4, -4, -4, -4, -5, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell038_accepted : cellCheck (⟨191088401/63700992,143316301/47775744,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell039_accepted : cellCheck (⟨143316301/47775744,31848067/10616832,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell040_accepted : cellCheck (⟨31848067/10616832,71658151/23887872,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell041_accepted : cellCheck (⟨71658151/23887872,764353613/254803968,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell042_accepted : cellCheck (⟨764353613/254803968,1146530423/382205952,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell043_accepted : cellCheck (⟨1146530423/382205952,573265213/191102976,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell044_accepted : cellCheck (⟨573265213/191102976,2293060859/764411904,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell045_accepted : cellCheck (⟨2293060859/764411904,21232045/7077888,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -3]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell046_accepted : cellCheck (⟨21232045/7077888,905900587/301989888,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -3, -2]⟩ : Cell) = true := by decide +kernel
private theorem cells00_cell047_accepted : cellCheck (⟨905900587/301989888,293511790189/97844723712,[5, -4, -4, -4, -4, -4, -4, -5, -2, -2, -2, -2, -2, -2, -2, -2, -3, -2, -3]⟩ : Cell) = true := by decide +kernel

theorem cells00_accepted : cells00.all cellCheck = true := by
  simp only [cells00, List.all_cons, List.all_nil, Bool.and_self, cells00_cell000_accepted, cells00_cell001_accepted, cells00_cell002_accepted, cells00_cell003_accepted, cells00_cell004_accepted, cells00_cell005_accepted, cells00_cell006_accepted, cells00_cell007_accepted, cells00_cell008_accepted, cells00_cell009_accepted, cells00_cell010_accepted, cells00_cell011_accepted, cells00_cell012_accepted, cells00_cell013_accepted, cells00_cell014_accepted, cells00_cell015_accepted, cells00_cell016_accepted, cells00_cell017_accepted, cells00_cell018_accepted, cells00_cell019_accepted, cells00_cell020_accepted, cells00_cell021_accepted, cells00_cell022_accepted, cells00_cell023_accepted, cells00_cell024_accepted, cells00_cell025_accepted, cells00_cell026_accepted, cells00_cell027_accepted, cells00_cell028_accepted, cells00_cell029_accepted, cells00_cell030_accepted, cells00_cell031_accepted, cells00_cell032_accepted, cells00_cell033_accepted, cells00_cell034_accepted, cells00_cell035_accepted, cells00_cell036_accepted, cells00_cell037_accepted, cells00_cell038_accepted, cells00_cell039_accepted, cells00_cell040_accepted, cells00_cell041_accepted, cells00_cell042_accepted, cells00_cell043_accepted, cells00_cell044_accepted, cells00_cell045_accepted, cells00_cell046_accepted, cells00_cell047_accepted]
end ArithmeticTopology.CompactEntryData
#print axioms ArithmeticTopology.CompactEntryData.cells00_accepted
