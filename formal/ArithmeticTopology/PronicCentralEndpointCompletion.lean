import ArithmeticTopology.CentralGuardCells
import ArithmeticTopology.LowQGuardCells

/-! Complementary endpoint inequalities for the exact central chains. -/
noncomputable section
set_option maxHeartbeats 0
namespace ArithmeticTopology.PronicCentralEndpointCompletion
open PronicFixedCells PronicCentralCells LowQGuardCells

private def n_d4_first_upperV (q:ℝ):ℝ := 2886181963170046 + 211671554067096*(q-96) + 6653137750158*(q-96)^2 + 116177036360*(q-96)^3 + 1217216523*(q-96)^4 + 7651902*(q-96)^5 + 26724*(q-96)^6 + 40*(q-96)^7
private def d_d4_first_upperV (q:ℝ):ℝ := 224889216046202880 + 18802221610696704*(q-96) + 687744200171520*(q-96)^2 + 14374933145088*(q-96)^3 + 187786308484*(q-96)^4 + 1570005476*(q-96)^5 + 8203848*(q-96)^6 + 24496*(q-96)^7 + 32*(q-96)^8
theorem d4_first_upperV {q:ℝ} (hq:96≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4))-(-1/2) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_first_upperV q*(upperV q (Phi q 0 [] (etaPhi q 4))-(-1/2))=n_d4_first_upperV q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d4_first_upperV,n_d4_first_upperV,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d4_first_upperV q := by unfold n_d4_first_upperV;positivity
  have hd:0<d_d4_first_upperV q := by unfold d_d4_first_upperV;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_first_upperS (q:ℝ):ℝ := 4033135145726206 + 295869371921304*(q-96) + 9302119780602*(q-96)^2 + 162477344262*(q-96)^3 + 1702771685*(q-96)^4 + 10707122*(q-96)^5 + 37404*(q-96)^6 + 56*(q-96)^7
private def d_d4_first_upperS (q:ℝ):ℝ := 2342596000481280 + 171454433439744*(q-96) + 5378018403456*(q-96)^2 + 93717861892*(q-96)^3 + 979879652*(q-96)^4 + 6147144*(q-96)^5 + 21424*(q-96)^6 + 32*(q-96)^7
theorem d4_first_upperS {q:ℝ} (hq:96≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4))-(-1/2) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_first_upperS q*(upperS q (Phi q 0 [] (etaPhi q 4))-(-1/2))=n_d4_first_upperS q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d4_first_upperS,n_d4_first_upperS,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d4_first_upperS q := by unfold n_d4_first_upperS;positivity
  have hd:0<d_d4_first_upperS q := by unfold d_d4_first_upperS;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_last_lowerV (q:ℝ):ℝ := 7223971336051942 + 532709143439544*(q-96) + 16835418228394*(q-96)^2 + 295584845586*(q-96)^3 + 3113789463*(q-96)^4 + 19680934*(q-96)^5 + 69108*(q-96)^6 + 104*(q-96)^7
private def d_d4_last_lowerV (q:ℝ):ℝ := 30453748006256640 + 2228907634716672*(q-96) + 69914239244928*(q-96)^2 + 1218332204596*(q-96)^3 + 12738435476*(q-96)^4 + 79912872*(q-96)^5 + 278512*(q-96)^6 + 416*(q-96)^7
theorem d4_last_lowerV {q:ℝ} (hq:96≤q) : 0 < -lowerV q (PronicCentralCells.P q [] (etaP q 4)) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_last_lowerV q*(-lowerV q (PronicCentralCells.P q [] (etaP q 4)))=n_d4_last_lowerV q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d4_last_lowerV,n_d4_last_lowerV,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d4_last_lowerV q := by unfold n_d4_last_lowerV;positivity
  have hd:0<d_d4_last_lowerV q := by unfold d_d4_last_lowerV;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_last_lowerS (q:ℝ):ℝ := 59180068894831462 + 4349198975639700*(q-96) + 136982847814441*(q-96)^2 + 2396903132720*(q-96)^3 + 25164360832*(q-96)^4 + 158515760*(q-96)^5 + 554736*(q-96)^6 + 832*(q-96)^7
private def d_d4_last_lowerS (q:ℝ):ℝ := 317226541731840 + 19913344718592*(q-96) + 520842651316*(q-96)^2 + 7265516180*(q-96)^3 + 57009576*(q-96)^4 + 238576*(q-96)^5 + 416*(q-96)^6
theorem d4_last_lowerS {q:ℝ} (hq:96≤q) : 0 < -lowerS q (PronicCentralCells.P q [] (etaP q 4)) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_last_lowerS q*(-lowerS q (PronicCentralCells.P q [] (etaP q 4)))=n_d4_last_lowerS q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d4_last_lowerS,n_d4_last_lowerS,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d4_last_lowerS q := by unfold n_d4_last_lowerS;positivity
  have hd:0<d_d4_last_lowerS q := by unfold d_d4_last_lowerS;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_first_upperV (q:ℝ):ℝ := 261212201026 + 135074504740*(q-16) + 30562713442*(q-16)^2 + 3952255300*(q-16)^3 + 319491893*(q-16)^4 + 16532664*(q-16)^5 + 534808*(q-16)^6 + 9888*(q-16)^7 + 80*(q-16)^8
private def d_d5_first_upperV (q:ℝ):ℝ := 3631432335360 + 2087097401344*(q-16) + 533089118208*(q-16)^2 + 79423432448*(q-16)^3 + 7606537020*(q-16)^4 + 485634084*(q-16)^5 + 20668800*(q-16)^6 + 565472*(q-16)^7 + 9024*(q-16)^8 + 64*(q-16)^9
theorem d5_first_upperV {q:ℝ} (hq:16≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5))-(-1/2) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_first_upperV q*(upperV q (Phi q 0 [] (etaPhi q 5))-(-1/2))=n_d5_first_upperV q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d5_first_upperV,n_d5_first_upperV,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d5_first_upperV q := by unfold n_d5_first_upperV;positivity
  have hd:0<d_d5_first_upperV q := by unfold d_d5_first_upperV;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_first_upperS (q:ℝ):ℝ := 360597652546 + 186846949028*(q-16) + 42361367110*(q-16)^2 + 5488572830*(q-16)^3 + 444500935*(q-16)^4 + 23041432*(q-16)^5 + 746568*(q-16)^6 + 13824*(q-16)^7 + 112*(q-16)^8
private def d_d5_first_upperS (q:ℝ):ℝ := 226964520960 + 116258305024*(q-16) + 26051925824*(q-16)^2 + 3335719164*(q-16)^3 + 266926116*(q-16)^4 + 13669248*(q-16)^5 + 437472*(q-16)^6 + 8000*(q-16)^7 + 64*(q-16)^8
theorem d5_first_upperS {q:ℝ} (hq:16≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5))-(-1/2) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_first_upperS q*(upperS q (Phi q 0 [] (etaPhi q 5))-(-1/2))=n_d5_first_upperS q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d5_first_upperS,n_d5_first_upperS,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d5_first_upperS q := by unfold n_d5_first_upperS;positivity
  have hd:0<d_d5_first_upperS q := by unfold d_d5_first_upperS;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_last_lowerV (q:ℝ):ℝ := 531994840922 + 283905475924*(q-16) + 66273701478*(q-16)^2 + 8839359426*(q-16)^3 + 736796365*(q-16)^4 + 39303368*(q-16)^5 + 1310296*(q-16)^6 + 24960*(q-16)^7 + 208*(q-16)^8
private def d_d5_last_lowerV (q:ℝ):ℝ := 2950538772480 + 1511357965312*(q-16) + 338675035712*(q-16)^2 + 43364349132*(q-16)^3 + 3470039508*(q-16)^4 + 177700224*(q-16)^5 + 5687136*(q-16)^6 + 104000*(q-16)^7 + 832*(q-16)^8
theorem d5_last_lowerV {q:ℝ} (hq:16≤q) : 0 < -lowerV q (PronicCentralCells.P q [] (etaP q 5)) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_last_lowerV q*(-lowerV q (PronicCentralCells.P q [] (etaP q 5)))=n_d5_last_lowerV q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d5_last_lowerV,n_d5_last_lowerV,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d5_last_lowerV q := by unfold n_d5_last_lowerV;positivity
  have hd:0<d_d5_last_lowerV q := by unfold d_d5_last_lowerV;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_last_lowerS (q:ℝ):ℝ := 4946754846362 + 2589823482840*(q-16) + 593195971871*(q-16)^2 + 77640381474*(q-16)^3 + 6351198880*(q-16)^4 + 332507344*(q-16)^5 + 10879856*(q-16)^6 + 203424*(q-16)^7 + 1664*(q-16)^8
private def d_d5_last_lowerS (q:ℝ):ℝ := 184408673280 + 82934330752*(q-16) + 15983794060*(q-16)^2 + 1711284692*(q-16)^3 + 109922176*(q-16)^4 + 4236128*(q-16)^5 + 90688*(q-16)^6 + 832*(q-16)^7
theorem d5_last_lowerS {q:ℝ} (hq:16≤q) : 0 < -lowerS q (PronicCentralCells.P q [] (etaP q 5)) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_last_lowerS q*(-lowerS q (PronicCentralCells.P q [] (etaP q 5)))=n_d5_last_lowerS q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d5_last_lowerS,n_d5_last_lowerS,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d5_last_lowerS q := by unfold n_d5_last_lowerS;positivity
  have hd:0<d_d5_last_lowerS q := by unfold d_d5_last_lowerS;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_first_upperV (q:ℝ):ℝ := 11677661822 + 14022904448*(q-8) + 7487262630*(q-8)^2 + 2333306848*(q-8)^3 + 467757283*(q-8)^4 + 62558258*(q-8)^5 + 5581784*(q-8)^6 + 320400*(q-8)^7 + 10736*(q-8)^8 + 160*(q-8)^9
private def d_d6_first_upperV (q:ℝ):ℝ := 87091200000 + 114048000000*(q-8) + 67193280000*(q-8)^2 + 23454864000*(q-8)^3 + 5371832100*(q-8)^4 + 843468116*(q-8)^5 + 91953096*(q-8)^6 + 6872608*(q-8)^7 + 337024*(q-8)^8 + 9792*(q-8)^9 + 128*(q-8)^10
theorem d6_first_upperV {q:ℝ} (hq:8≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6))-(-1/2) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_first_upperV q*(upperV q (Phi q 0 [] (etaPhi q 6))-(-1/2))=n_d6_first_upperV q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d6_first_upperV,n_d6_first_upperV,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d6_first_upperV q := by unfold n_d6_first_upperV;positivity
  have hd:0<d_d6_first_upperV q := by unfold d_d6_first_upperV;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_first_upperS (q:ℝ):ℝ := 15770699134 + 19034403008*(q-8) + 10213853234*(q-8)^2 + 3198225358*(q-8)^3 + 644017125*(q-8)^4 + 86486390*(q-8)^5 + 7745640*(q-8)^6 + 446096*(q-8)^7 + 14992*(q-8)^8 + 224*(q-8)^9
private def d_d6_first_upperS (q:ℝ):ℝ := 10886400000 + 12895200000*(q-8) + 6787260000*(q-8)^2 + 2083450500*(q-8)^3 + 411047700*(q-8)^4 + 54052552*(q-8)^5 + 4737568*(q-8)^6 + 266880*(q-8)^7 + 8768*(q-8)^8 + 128*(q-8)^9
theorem d6_first_upperS {q:ℝ} (hq:8≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6))-(-1/2) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_first_upperS q*(upperS q (Phi q 0 [] (etaPhi q 6))-(-1/2))=n_d6_first_upperS q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d6_first_upperS,n_d6_first_upperS,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d6_first_upperS q := by unfold n_d6_first_upperS;positivity
  have hd:0<d_d6_first_upperS q := by unfold d_d6_first_upperS;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_last_lowerV (q:ℝ):ℝ := 17965488486 + 22924041024*(q-8) + 12998028690*(q-8)^2 + 4299606474*(q-8)^3 + 914495079*(q-8)^4 + 129691666*(q-8)^5 + 12262328*(q-8)^6 + 745264*(q-8)^7 + 26416*(q-8)^8 + 416*(q-8)^9
private def d_d6_last_lowerV (q:ℝ):ℝ := 141523200000 + 167637600000*(q-8) + 88234380000*(q-8)^2 + 27084856500*(q-8)^3 + 5343620100*(q-8)^4 + 702683176*(q-8)^5 + 61588384*(q-8)^6 + 3469440*(q-8)^7 + 113984*(q-8)^8 + 1664*(q-8)^9
theorem d6_last_lowerV {q:ℝ} (hq:8≤q) : 0 < -lowerV q (PronicCentralCells.P q [] (etaP q 6)) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_last_lowerV q*(-lowerV q (PronicCentralCells.P q [] (etaP q 6)))=n_d6_last_lowerV q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d6_last_lowerV,n_d6_last_lowerV,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d6_last_lowerV q := by unfold n_d6_last_lowerV;positivity
  have hd:0<d_d6_last_lowerV q := by unfold d_d6_last_lowerV;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_last_lowerS (q:ℝ):ℝ := 197133774342 + 242858313804*(q-8) + 132979252017*(q-8)^2 + 42476540604*(q-8)^3 + 8722486500*(q-8)^4 + 1194110320*(q-8)^5 + 108981808*(q-8)^6 + 6393920*(q-8)^7 + 218816*(q-8)^8 + 3328*(q-8)^9
private def d_d6_last_lowerS (q:ℝ):ℝ := 17690400000 + 18743400000*(q-8) + 8686372500*(q-8)^2 + 2299810500*(q-8)^3 + 380476200*(q-8)^4 + 40275872*(q-8)^5 + 2664064*(q-8)^6 + 100672*(q-8)^7 + 1664*(q-8)^8
theorem d6_last_lowerS {q:ℝ} (hq:8≤q) : 0 < -lowerS q (PronicCentralCells.P q [] (etaP q 6)) := by
  have hq0:0<q := by linarith
  have ha:0<q-1 := by linarith
  have ht:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_last_lowerS q*(-lowerS q (PronicCentralCells.P q [] (etaP q 6)))=n_d6_last_lowerS q := by
    dsimp only [upperV,upperS,lowerV,lowerS,Phi,PronicCentralCells.P,evolve,basePhi,baseP,etaPhi,etaP,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,d_d6_last_lowerS,n_d6_last_lowerS,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha.ne',ht.ne']
    ring
  have hn:0<n_d6_last_lowerS q := by unfold n_d6_last_lowerS;positivity
  have hd:0<d_d6_last_lowerS q := by unfold d_d6_last_lowerS;positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

theorem q4_first_lowerV : 0 < (-1/2)-lowerV 4 q4c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,q4c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q4_first_upperV : 0 < upperV 4 q4c5-(-1/2) := by
  norm_num [lowerV,lowerS,upperV,upperS,q4c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q4_first_lowerS : 0 < (-1/2)-lowerS 4 q4c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,q4c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q4_first_upperS : 0 < upperS 4 q4c5-(-1/2) := by
  norm_num [lowerV,lowerS,upperV,upperS,q4c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q5_first_lowerV : 0 < (-1/2)-lowerV 5 q5c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,q5c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q5_first_upperV : 0 < upperV 5 q5c5-(-1/2) := by
  norm_num [lowerV,lowerS,upperV,upperS,q5c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q5_first_lowerS : 0 < (-1/2)-lowerS 5 q5c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,q5c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q5_first_upperS : 0 < upperS 5 q5c5-(-1/2) := by
  norm_num [lowerV,lowerS,upperV,upperS,q5c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q6_first_lowerV : 0 < (-1/2)-lowerV 6 q6c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,q6c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q6_first_upperV : 0 < upperV 6 q6c5-(-1/2) := by
  norm_num [lowerV,lowerS,upperV,upperS,q6c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q6_first_lowerS : 0 < (-1/2)-lowerS 6 q6c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,q6c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q6_first_upperS : 0 < upperS 6 q6c5-(-1/2) := by
  norm_num [lowerV,lowerS,upperV,upperS,q6c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q7_first_lowerV : 0 < (-1/2)-lowerV 7 q7c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,q7c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q7_first_upperV : 0 < upperV 7 q7c5-(-1/2) := by
  norm_num [lowerV,lowerS,upperV,upperS,q7c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q7_first_lowerS : 0 < (-1/2)-lowerS 7 q7c5 := by
  norm_num [lowerV,lowerS,upperV,upperS,q7c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

theorem q7_first_upperS : 0 < upperS 7 q7c5-(-1/2) := by
  norm_num [lowerV,lowerS,upperV,upperS,q7c5,R,evolve,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0]

end ArithmeticTopology.PronicCentralEndpointCompletion
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d4_first_upperV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d4_first_upperS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d4_last_lowerV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d4_last_lowerS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d5_first_upperV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d5_first_upperS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d5_last_lowerV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d5_last_lowerS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d6_first_upperV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d6_first_upperS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d6_last_lowerV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.d6_last_lowerS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q4_first_lowerV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q4_first_upperV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q4_first_lowerS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q4_first_upperS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q5_first_lowerV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q5_first_upperV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q5_first_lowerS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q5_first_upperS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q6_first_lowerV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q6_first_upperV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q6_first_lowerS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q6_first_upperS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q7_first_lowerV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q7_first_upperV
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q7_first_lowerS
#print axioms ArithmeticTopology.PronicCentralEndpointCompletion.q7_first_upperS
