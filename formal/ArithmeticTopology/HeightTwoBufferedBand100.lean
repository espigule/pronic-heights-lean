import ArithmeticTopology.HeightTwoReturnBand100
import ArithmeticTopology.HeightTwoBufferedReflection

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ArithmeticTopology.HeightTwoBufferedBand100
open HeightTwoReturnBand100 HeightTwoDiamond CentralWords HeightTwoBufferedReflection

private theorem region0_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region0.cuts u v) :
    gauge (run r⁻¹ (state u v) region0.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region0.word region0.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region1_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region1.cuts u v) :
    gauge (run r⁻¹ (state u v) region1.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region1.word region1.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region2_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region2.cuts u v) :
    gauge (run r⁻¹ (state u v) region2.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region2.word region2.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region3_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region3.cuts u v) :
    gauge (run r⁻¹ (state u v) region3.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region3.word region3.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region4_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region4.cuts u v) :
    gauge (run r⁻¹ (state u v) region4.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region4.word region4.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region5_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region5.cuts u v) :
    gauge (run r⁻¹ (state u v) region5.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region5.word region5.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region14_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region14.cuts u v) :
    gauge (run r⁻¹ (state u v) region14.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region14.word region14.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region15_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region15.cuts u v) :
    gauge (run r⁻¹ (state u v) region15.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region15.word region15.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region19_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region19.cuts u v) :
    gauge (run r⁻¹ (state u v) region19.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region19.word region19.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region27_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region27.cuts u v) :
    gauge (run r⁻¹ (state u v) region27.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region27.word region27.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region35_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region35.cuts u v) :
    gauge (run r⁻¹ (state u v) region35.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region35.word region35.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region38_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region38.cuts u v) :
    gauge (run r⁻¹ (state u v) region38.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region38.word region38.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region39_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region39.cuts u v) :
    gauge (run r⁻¹ (state u v) region39.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region39.word region39.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region40_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region40.cuts u v) :
    gauge (run r⁻¹ (state u v) region40.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region40.word region40.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region46_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region46.cuts u v) :
    gauge (run r⁻¹ (state u v) region46.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region46.word region46.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region57_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region57.cuts u v) :
    gauge (run r⁻¹ (state u v) region57.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region57.word region57.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region62_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region62.cuts u v) :
    gauge (run r⁻¹ (state u v) region62.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region62.word region62.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region63_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region63.cuts u v) :
    gauge (run r⁻¹ (state u v) region63.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region63.word region63.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region68_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region68.cuts u v) :
    gauge (run r⁻¹ (state u v) region68.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region68.word region68.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region78_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region78.cuts u v) :
    gauge (run r⁻¹ (state u v) region78.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region78.word region78.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region84_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region84.cuts u v) :
    gauge (run r⁻¹ (state u v) region84.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region84.word region84.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region85_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region85.cuts u v) :
    gauge (run r⁻¹ (state u v) region85.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region85.word region85.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region86_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region86.cuts u v) :
    gauge (run r⁻¹ (state u v) region86.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region86.word region86.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region112_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region112.cuts u v) :
    gauge (run r⁻¹ (state u v) region112.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region112.word region112.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region116_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region116.cuts u v) :
    gauge (run r⁻¹ (state u v) region116.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region116.word region116.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region138_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region138.cuts u v) :
    gauge (run r⁻¹ (state u v) region138.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region138.word region138.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region139_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region139.cuts u v) :
    gauge (run r⁻¹ (state u v) region139.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region139.word region139.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region140_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region140.cuts u v) :
    gauge (run r⁻¹ (state u v) region140.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region140.word region140.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region165_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region165.cuts u v) :
    gauge (run r⁻¹ (state u v) region165.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region165.word region165.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region169_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region169.cuts u v) :
    gauge (run r⁻¹ (state u v) region169.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region169.word region169.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region192_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region192.cuts u v) :
    gauge (run r⁻¹ (state u v) region192.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region192.word region192.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region222_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region222.cuts u v) :
    gauge (run r⁻¹ (state u v) region222.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region222.word region222.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region227_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region227.cuts u v) :
    gauge (run r⁻¹ (state u v) region227.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region227.word region227.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region228_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region228.cuts u v) :
    gauge (run r⁻¹ (state u v) region228.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region228.word region228.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region230_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region230.cuts u v) :
    gauge (run r⁻¹ (state u v) region230.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region230.word region230.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region231_buffer {r u v:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region231.cuts u v) :
    gauge (run r⁻¹ (state u v) region231.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (160000000/294017671:ℚ) (2560000000/4704014519:ℚ)
    (by norm_num) region231.word region231.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

theorem returns {r:ℝ} (hl:((160000000/294017671:ℚ):ℝ)≤r) (hr:r≤((2560000000/4704014519:ℚ):ℝ)) :
    ∀s:ℝ×ℝ, diamond s → ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      0<ds.length ∧ ds.length≤10 ∧ gauge (run r⁻¹ s ds)≤1-(1:ℝ)/1000000000000000 := by
  apply HeightTwoBufferedReflection.return_of_half
  intro u v hu0 hu1 hv0 hv1
  apply HeightTwoBufferedStripChecker.stripsCheck_buffered 0 strips checked
    (List.length_pos_iff.mp (by decide +kernel)) ?_ hl hr (by simpa using hu0) hu1 hv0 hv1
  simp (config := {maxSteps := 1000000}) only [strips,List.forall_mem_cons,List.forall_mem_nil,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨region5_buffer,⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,⟨region3_buffer,⟨region4_buffer,region27_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region5_buffer,⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,⟨region3_buffer,region4_buffer⟩⟩⟩⟩⟩,⟨⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,⟨region3_buffer,region4_buffer⟩⟩⟩⟩,⟨⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,region3_buffer⟩⟩⟩,⟨⟨region1_buffer,⟨region2_buffer,region3_buffer⟩⟩,⟨⟨region1_buffer,⟨region2_buffer,region3_buffer⟩⟩,⟨⟨region1_buffer,⟨region2_buffer,region3_buffer⟩⟩,⟨⟨region1_buffer,⟨region38_buffer,⟨region2_buffer,region3_buffer⟩⟩⟩,⟨⟨region1_buffer,⟨region38_buffer,⟨region2_buffer,⟨region46_buffer,region3_buffer⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,⟨region46_buffer,region19_buffer⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,⟨region46_buffer,region19_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,⟨region78_buffer,⟨region46_buffer,region19_buffer⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,⟨region78_buffer,region46_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,⟨region78_buffer,region46_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,⟨region78_buffer,region46_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,region78_buffer⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,region78_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,⟨region68_buffer,region78_buffer⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region15_buffer,⟨region2_buffer,region68_buffer⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region15_buffer,region2_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region86_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region15_buffer,region2_buffer⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region85_buffer,⟨region86_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region15_buffer,region2_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region35_buffer,⟨region86_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region15_buffer,region2_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region35_buffer,⟨region85_buffer,⟨region86_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,⟨region15_buffer,region2_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region35_buffer,⟨region85_buffer,⟨region86_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region35_buffer,⟨region116_buffer,⟨region86_buffer,⟨region57_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region35_buffer,⟨region112_buffer,⟨region116_buffer,⟨region86_buffer,⟨region57_buffer,⟨region63_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region35_buffer,⟨region112_buffer,⟨region116_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region112_buffer,⟨region116_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region112_buffer,⟨region116_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region15_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region112_buffer,⟨region116_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,⟨region40_buffer,region15_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region140_buffer,⟨region112_buffer,⟨region116_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,⟨region40_buffer,region15_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region139_buffer,⟨region140_buffer,⟨region112_buffer,⟨region116_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region40_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region139_buffer,⟨region140_buffer,⟨region112_buffer,⟨region116_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region40_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region139_buffer,⟨region140_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region40_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region139_buffer,⟨region140_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region40_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region169_buffer,⟨region140_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region40_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region165_buffer,⟨region169_buffer,⟨region140_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region40_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region165_buffer,⟨region169_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region40_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region192_buffer,⟨region165_buffer,⟨region169_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,⟨region39_buffer,region40_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region192_buffer,⟨region165_buffer,⟨region169_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region39_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region227_buffer,⟨region192_buffer,⟨region165_buffer,⟨region169_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region39_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region192_buffer,⟨region165_buffer,⟨region169_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region39_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region227_buffer,⟨region192_buffer,⟨region165_buffer,⟨region169_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region39_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region227_buffer,⟨region192_buffer,⟨region165_buffer,⟨region169_buffer,⟨region112_buffer,⟨region86_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region39_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region227_buffer,⟨region192_buffer,⟨region165_buffer,⟨region169_buffer,⟨region112_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region39_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region227_buffer,⟨region192_buffer,⟨region165_buffer,⟨region140_buffer,⟨region112_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region39_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region231_buffer,⟨region227_buffer,⟨region192_buffer,⟨region165_buffer,⟨region140_buffer,⟨region112_buffer,⟨region57_buffer,⟨region38_buffer,⟨region14_buffer,region39_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region231_buffer,⟨region227_buffer,⟨region192_buffer,⟨region165_buffer,⟨region140_buffer,⟨region112_buffer,⟨region57_buffer,⟨region38_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region231_buffer,⟨region227_buffer,⟨region165_buffer,⟨region140_buffer,⟨region112_buffer,⟨region57_buffer,⟨region38_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region222_buffer,⟨region231_buffer,⟨region227_buffer,⟨region165_buffer,⟨region140_buffer,⟨region112_buffer,⟨region57_buffer,⟨region38_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region165_buffer,⟨region140_buffer,⟨region112_buffer,⟨region57_buffer,⟨region38_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region165_buffer,⟨region140_buffer,⟨region112_buffer,⟨region57_buffer,⟨region38_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region165_buffer,⟨region140_buffer,⟨region112_buffer,⟨region57_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region230_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region165_buffer,⟨region140_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region230_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region165_buffer,⟨region112_buffer,⟨region57_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region230_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region165_buffer,⟨region112_buffer,⟨region57_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region230_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region165_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region230_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region165_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region230_buffer,⟨region222_buffer,⟨region231_buffer,⟨region192_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region230_buffer,⟨region222_buffer,⟨region231_buffer,⟨region165_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region230_buffer,⟨region222_buffer,⟨region231_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region230_buffer,⟨region222_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region230_buffer,⟨region222_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region230_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region228_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region138_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩,⟨⟨region35_buffer,⟨region84_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩⟩,⟨⟨region84_buffer,⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩⟩,⟨⟨region62_buffer,⟨region63_buffer,region14_buffer⟩⟩,⟨⟨region62_buffer,⟨region38_buffer,region14_buffer⟩⟩,⟨⟨region62_buffer,region14_buffer⟩,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ArithmeticTopology.HeightTwoBufferedBand100
#print axioms ArithmeticTopology.HeightTwoBufferedBand100.returns
