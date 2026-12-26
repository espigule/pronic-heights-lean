import Gaps.Height1Sep
import Gaps.Height1Land

/-!
# Theorem E at height one
-/

set_option exponentiation.threshold 2000

namespace Pronic.Gaps.Height1

/-- The complete data of height 1. -/
noncomputable def checks : Checks 1 where
  ps := ps
  n₀ := 518
  pats := pats
  rps := pats.map List.reverse
  Nk := numK
  Nc := num
  Ns := numS
  par := par
  Z := 88715274468449482531456755
  m0n := 18265025
  m1n := 18265028
  md := 1000000
  Fc := 8
  cmax := 5
  fc := 17
  mc := 40
  lev := 10
  lim := 1446244239833091247987765883107046342269982694404513551771238
  Fl := 178
  Fr := 8
  Fd := 13
  Fp := 16
  A1 := 7789017490326156684582790207028225468039709498181238754847220562484924089993868296056270276701097658381736954040207820511
  A2 := 7789017490326156684582790207028225468039709498181238754847220562484924089993868296056270276701097658381736954040207820512
  B1 := 15705530415143781077354472106373828661117852847127088519603357814967436207281295426928671976767276225155035018421122894278
  B2 := 15705530415143781077354472106373828661117852847127088519603357814967436207281295426928671988645625664354814530838351085493
  a1 := 7789017490326156684582790207028225468039709498181238754847220562484924089993868296056270276701097658381736954040207820511
  a2 := 7789017490326156684582790207028225468039709498181238754847220562484924089993868296056270276701097658381736954040207820512
  b1 := 15705530415143781077354472106373828661117852847127088519603357814967436207281295426928671982706450944754924774629736989885
  b2 := 15705530415143781077354472106373828661117852847127088519603357814967436207281295426928671982706450944754924774629736989886
  w1n := 1435354142399878464362991026755287269179487708364240922612993185695814482717925232492841219743921464757516719616475336677
  w2n := 1435354142399878464362991026816504538850114791994572776572830803879729237084443038521778291591556815488947294390217282532
  y1n := 4219489977235695076026548567596268586764467095806591129830117741514017823571299361358298603585358359530411170446579022550
  y2n := 4219489977235695076026548599247739200730769337725569502721723691113896376468949865031021588042916947177451630839173925481
  Xa := 1435354142399878464362991026755287243356988927495155026053801465665695739420867304200606091437327899351040499448063390380
  Yb := 4219489977235695076026548599247739226553268118594655399280915411144015119766007793323256716349510512583927851007585871778
  MU := 11369628981474670188294260245572470729976158798275274225007434808224189169746105152312571614144968707429417423699805689618
  Xc := 893223075729572044321672858667037321494081599759693972273700
  Xd := 893223075729572044321672858705132938006387826720834136729298
  ps₀ := ps.take 14
  ps₁ := ps.drop 14
  Nb := numB
  Zb := 88715274468449482531353062
  m0b := 4488
  m1b := 19455
  mdb := 1000
  c1 := 7789015347058757872448660792615312705539853804525430706591704913037658161256342022078078734095454435867336862240575083131
  c2 := 7789019633593555496716919621441138230539565191837046803102736211932190018731394570034461819306740880896137045839840557892
  d1 := 15691328040814303080111364550927812095809039465266527790282789188506462645360202800358208933263410186682027307183886878671
  d2 := 15719732789473259074597579661819845226426666228987649248923926441428409769202388053499135032149491702827822242075587101099
  Fb := 5
  gb := 1676746668723803498427652928353655526699956807060363039489018620031566168063061928579204407584528276916368524939747067
  Cb := 5603482235448591639553344603246535767295461570439415022842530803693205339776545392346330416617899094215909883180862060626
  Nt := numT
  Ft := 18
  s₀ := 576460752303423488
  tiles := tiles
  α := 0.668475532210060595410955
  τ := 0.668475532210060595411166
  T := 0.6685
  ρ := 0.0000000000000000000001
  σ := 0.000000000000000000005
  err := 0.00000000000000000000000000000000001
  l := 0.668475532210060595411055045143681381898218770065637697553431130311124120816938390092599439306
  r := 0.668475532210060595411055045143681381898218770065637697553431130311124120816938390092599439347
  r' := 0.668475532210060595411055045143681381898218770065637697553431130311124120816938390092599439467
  δ := 0.0000001
  θ := 1.000001
  ν₁ := 0.0005
  ν₂ := 0.0599
  Φ := 0.0022
  η := 1.01
  κ := 0.000000001
  ε₁ := 0.0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023
  ε₂ := 0.00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015
  ζ := 0.0001
  e₁ := 0.0055
  e₂ := 0.00000083
  N := 100
  J := 8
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
    have h : tiles.getLast?.getD 0 = 770584524238025177 := by decide +kernel
    rw [h]; norm_num [numT]

/-- At height 1 the real double zeros, their complement and the diagonal set have infinitely many
components. -/
theorem split : Spec.RealTracesSplit 1 := checks.split

/-- **Theorem E at height 1**: the gaps next to the least double zero. -/
theorem gaps : Spec.GapsNearMin 1 (1 / 10 ^ 87) := checks.gaps (by
  change (0.668475532210060595411055045143681381898218770065637697553431130311124120816938390092599439467 : ℝ) - 0.668475532210060595411055045143681381898218770065637697553431130311124120816938390092599439306 < _
  norm_num)

end Pronic.Gaps.Height1
