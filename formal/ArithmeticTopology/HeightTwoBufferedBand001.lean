import ArithmeticTopology.HeightTwoReturnBand001
import ArithmeticTopology.HeightTwoBufferedReflection

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ArithmeticTopology.HeightTwoBufferedBand001
open HeightTwoReturnBand001 HeightTwoDiamond CentralWords HeightTwoBufferedReflection

private theorem region0_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region0.cuts u v) :
    gauge (run r⁻¹ (state u v) region0.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region0.word region0.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region1_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region1.cuts u v) :
    gauge (run r⁻¹ (state u v) region1.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region1.word region1.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region2_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region2.cuts u v) :
    gauge (run r⁻¹ (state u v) region2.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region2.word region2.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region3_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region3.cuts u v) :
    gauge (run r⁻¹ (state u v) region3.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region3.word region3.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region4_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region4.cuts u v) :
    gauge (run r⁻¹ (state u v) region4.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region4.word region4.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region5_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region5.cuts u v) :
    gauge (run r⁻¹ (state u v) region5.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region5.word region5.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region14_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region14.cuts u v) :
    gauge (run r⁻¹ (state u v) region14.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region14.word region14.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region15_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region15.cuts u v) :
    gauge (run r⁻¹ (state u v) region15.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region15.word region15.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region19_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region19.cuts u v) :
    gauge (run r⁻¹ (state u v) region19.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region19.word region19.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region26_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region26.cuts u v) :
    gauge (run r⁻¹ (state u v) region26.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region26.word region26.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region27_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region27.cuts u v) :
    gauge (run r⁻¹ (state u v) region27.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region27.word region27.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region36_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region36.cuts u v) :
    gauge (run r⁻¹ (state u v) region36.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region36.word region36.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region38_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region38.cuts u v) :
    gauge (run r⁻¹ (state u v) region38.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region38.word region38.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region41_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region41.cuts u v) :
    gauge (run r⁻¹ (state u v) region41.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region41.word region41.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region56_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region56.cuts u v) :
    gauge (run r⁻¹ (state u v) region56.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region56.word region56.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

private theorem region63_buffer {r u v:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ))
    (hp:HeightTwoRegionChecker.Satisfies region63.cuts u v) :
    gauge (run r⁻¹ (state u v) region63.word)≤1-(1:ℝ)/1000000000000000 := by
  simpa only [gauge,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (HeightTwoBufferedRegionChecker.regionCheck_sound (1/1000000000000000) (10000000/17588217:ℚ) (20000000/34908217:ℚ)
    (by norm_num) region63.word region63.cuts (by decide +kernel) hl hr hp (by norm_num at hr ⊢; linarith)).2.2.2

theorem returns {r:ℝ} (hl:((10000000/17588217:ℚ):ℝ)≤r) (hr:r≤((20000000/34908217:ℚ):ℝ)) :
    ∀s:ℝ×ℝ, diamond s → ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      0<ds.length ∧ ds.length≤10 ∧ gauge (run r⁻¹ s ds)≤1-(1:ℝ)/1000000000000000 := by
  apply HeightTwoBufferedReflection.return_of_half
  intro u v hu0 hu1 hv0 hv1
  apply HeightTwoBufferedStripChecker.stripsCheck_buffered 0 strips checked
    (List.length_pos_iff.mp (by decide +kernel)) ?_ hl hr (by simpa using hu0) hu1 hv0 hv1
  simp (config := {maxSteps := 1000000}) only [strips,List.forall_mem_cons,List.forall_mem_nil,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨region5_buffer,⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,⟨region3_buffer,⟨region4_buffer,region27_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region5_buffer,⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,⟨region3_buffer,⟨region4_buffer,⟨region26_buffer,region27_buffer⟩⟩⟩⟩⟩⟩⟩,⟨⟨region5_buffer,⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,⟨region3_buffer,⟨region4_buffer,region26_buffer⟩⟩⟩⟩⟩⟩,⟨⟨region5_buffer,⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,⟨region3_buffer,region4_buffer⟩⟩⟩⟩⟩,⟨⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,⟨region3_buffer,region4_buffer⟩⟩⟩⟩,⟨⟨region0_buffer,⟨region1_buffer,⟨region2_buffer,region3_buffer⟩⟩⟩,⟨⟨region1_buffer,⟨region2_buffer,region3_buffer⟩⟩,⟨⟨region1_buffer,⟨region2_buffer,region3_buffer⟩⟩,⟨⟨region1_buffer,⟨region2_buffer,region3_buffer⟩⟩,⟨⟨region1_buffer,⟨region14_buffer,⟨region2_buffer,region19_buffer⟩⟩⟩,⟨⟨region1_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,region19_buffer⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,⟨region41_buffer,region19_buffer⟩⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region38_buffer,⟨region14_buffer,⟨region2_buffer,region41_buffer⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region38_buffer,⟨region14_buffer,region2_buffer⟩⟩⟩,⟨⟨region1_buffer,⟨region38_buffer,⟨region14_buffer,⟨region15_buffer,region2_buffer⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region36_buffer,⟨region14_buffer,⟨region15_buffer,region2_buffer⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region36_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩,⟨⟨region1_buffer,⟨region36_buffer,⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩⟩,⟨⟨region1_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩⟩,⟨⟨region56_buffer,⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩⟩,⟨⟨region63_buffer,⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩⟩,⟨⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩,⟨⟨region38_buffer,⟨region14_buffer,region15_buffer⟩⟩,⟨⟨region38_buffer,region14_buffer⟩,region14_buffer⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ArithmeticTopology.HeightTwoBufferedBand001
#print axioms ArithmeticTopology.HeightTwoBufferedBand001.returns
