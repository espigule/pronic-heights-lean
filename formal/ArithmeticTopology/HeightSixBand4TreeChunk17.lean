import ArithmeticTopology.HeightSixBand4TreeChunk16
import ArithmeticTopology.AnalyticReturnSchema

namespace ArithmeticTopology.HeightSixBand4
open BivariateInteger LinearHalfplaneCertificate AnalyticReturnSchema HeightSixAnalyticWords
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section

theorem node8 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    (h4:Holds c4 x P V)
    (h9:Holds c9 x P V)
    (h20:Holds c20 x P V)
    (h25:Holds c25 x P V)
    : Covered x P V := by
  exact four_tests (a:=c84) (b:=c85) (c:=c86) (d:=c87)
    (fun ha hb hc hd => checked_word (ds:=[-5]) (by decide) ha hb hc hd)
    (fun hf => False.elim (strict_farkas (a:=c88) (b:=c2) (c:=c25) (A:=1) (B:=0) (C:=1) (p:=p2) (by decide) (sign2 hl hu) (show Strict c88 x P V from hf) h2 h25))
    (fun ht0 hf => False.elim (strict_farkas (a:=c89) (b:=c1) (c:=c2) (A:=1) (B:=1) (C:=0) (p:=p79) (by decide) (sign79 hl hu) (show Strict c89 x P V from hf) h1 h2))
    (fun ht0 ht1 hf => node703 hl hu h0 h1 h2 h3 h4 h9 h20 h25 ht0 ht1 (strict_implies_holds (show Strict c90 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node704 hl hu h0 h1 h2 h3 h4 h9 h20 h25 ht0 ht1 ht2 (strict_implies_holds (show Strict c91 x P V from hf)))

theorem node7 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    (h8:Holds c8 x P V)
    (h12:Holds c12 x P V)
    (h13:Holds c13 x P V)
    (h14:Holds c14 x P V)
    (h19:Holds c19 x P V)
    : Covered x P V := by
  exact four_tests (a:=c60) (b:=c61) (c:=c62) (d:=c63)
    (fun ha hb hc hd => checked_word (ds:=[2]) (by decide) ha hb hc hd)
    (fun hf => node23 hl hu h0 h1 h2 h3 h8 h12 h13 h14 h19 (strict_implies_holds (show Strict c64 x P V from hf)))
    (fun ht0 hf => False.elim (strict_farkas (a:=c65) (b:=c3) (c:=c8) (A:=1) (B:=0) (C:=1) (p:=p2) (by decide) (sign2 hl hu) (show Strict c65 x P V from hf) h3 h8))
    (fun ht0 ht1 hf => node24 hl hu h0 h1 h2 h3 h8 h12 h13 h14 h19 ht0 ht1 (strict_implies_holds (show Strict c66 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node25 hl hu h0 h1 h2 h3 h8 h12 h13 h14 h19 ht0 ht1 ht2 (strict_implies_holds (show Strict c67 x P V from hf)))

theorem node6 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    (h8:Holds c8 x P V)
    (h12:Holds c12 x P V)
    (h13:Holds c13 x P V)
    (h18:Holds c18 x P V)
    : Covered x P V := by
  exact four_tests (a:=c28) (b:=c29) (c:=c30) (d:=c31)
    (fun ha hb hc hd => checked_word (ds:=[4]) (by decide) ha hb hc hd)
    (fun hf => False.elim (strict_farkas (a:=c32) (b:=c18) (c:=c12) (A:=1) (B:=0) (C:=1) (p:=p1) (by decide) (sign1 hl hu) (show Strict c32 x P V from hf) h18 h12))
    (fun ht0 hf => node11 hl hu h0 h1 h2 h3 h8 h12 h13 h18 ht0 (strict_implies_holds (show Strict c33 x P V from hf)))
    (fun ht0 ht1 hf => node12 hl hu h0 h1 h2 h3 h8 h12 h13 h18 ht0 ht1 (strict_implies_holds (show Strict c34 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node13 hl hu h0 h1 h2 h3 h8 h12 h13 h18 ht0 ht1 ht2 (strict_implies_holds (show Strict c35 x P V from hf)))

theorem node5 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    (h8:Holds c8 x P V)
    (h16:Holds c16 x P V)
    : Covered x P V := by
  exact four_tests (a:=c76) (b:=c77) (c:=c78) (d:=c79)
    (fun ha hb hc hd => checked_word (ds:=[5]) (by decide) ha hb hc hd)
    (fun hf => False.elim (strict_farkas (a:=c80) (b:=c0) (c:=c2) (A:=1) (B:=1) (C:=0) (p:=p79) (by decide) (sign79 hl hu) (show Strict c80 x P V from hf) h0 h2))
    (fun ht0 hf => False.elim (strict_farkas (a:=c81) (b:=c16) (c:=c2) (A:=1) (B:=1) (C:=0) (p:=p2) (by decide) (sign2 hl hu) (show Strict c81 x P V from hf) h16 h2))
    (fun ht0 ht1 hf => node701 hl hu h0 h1 h2 h3 h8 h16 ht0 ht1 (strict_implies_holds (show Strict c82 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node702 hl hu h0 h1 h2 h3 h8 h16 ht0 ht1 ht2 (strict_implies_holds (show Strict c83 x P V from hf)))

theorem node4 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    (h4:Holds c4 x P V)
    (h5:Holds c5 x P V)
    (h6:Holds c6 x P V)
    (h11:Holds c11 x P V)
    : Covered x P V := by
  exact four_tests (a:=c52) (b:=c53) (c:=c54) (d:=c55)
    (fun ha hb hc hd => checked_word (ds:=[-1]) (by decide) ha hb hc hd)
    (fun hf => node20 hl hu h0 h1 h2 h3 h4 h5 h6 h11 (strict_implies_holds (show Strict c56 x P V from hf)))
    (fun ht0 hf => False.elim (strict_farkas (a:=c57) (b:=c3) (c:=c5) (A:=1) (B:=0) (C:=1) (p:=p1) (by decide) (sign1 hl hu) (show Strict c57 x P V from hf) h3 h5))
    (fun ht0 ht1 hf => node21 hl hu h0 h1 h2 h3 h4 h5 h6 h11 ht0 ht1 (strict_implies_holds (show Strict c58 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node22 hl hu h0 h1 h2 h3 h4 h5 h6 h11 ht0 ht1 ht2 (strict_implies_holds (show Strict c59 x P V from hf)))

theorem node3 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    (h4:Holds c4 x P V)
    (h5:Holds c5 x P V)
    (h10:Holds c10 x P V)
    : Covered x P V := by
  exact four_tests (a:=c44) (b:=c45) (c:=c46) (d:=c47)
    (fun ha hb hc hd => checked_word (ds:=[1]) (by decide) ha hb hc hd)
    (fun hf => False.elim (strict_farkas (a:=c48) (b:=c2) (c:=c4) (A:=1) (B:=0) (C:=1) (p:=p1) (by decide) (sign1 hl hu) (show Strict c48 x P V from hf) h2 h4))
    (fun ht0 hf => node17 hl hu h0 h1 h2 h3 h4 h5 h10 ht0 (strict_implies_holds (show Strict c49 x P V from hf)))
    (fun ht0 ht1 hf => node18 hl hu h0 h1 h2 h3 h4 h5 h10 ht0 ht1 (strict_implies_holds (show Strict c50 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node19 hl hu h0 h1 h2 h3 h4 h5 h10 ht0 ht1 ht2 (strict_implies_holds (show Strict c51 x P V from hf)))

theorem node2 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    (h4:Holds c4 x P V)
    (h9:Holds c9 x P V)
    : Covered x P V := by
  exact four_tests (a:=c20) (b:=c21) (c:=c22) (d:=c23)
    (fun ha hb hc hd => checked_word (ds:=[-3]) (by decide) ha hb hc hd)
    (fun hf => False.elim (strict_farkas (a:=c24) (b:=c2) (c:=c9) (A:=1) (B:=0) (C:=1) (p:=p0) (by decide) (sign0 hl hu) (show Strict c24 x P V from hf) h2 h9))
    (fun ht0 hf => node8 hl hu h0 h1 h2 h3 h4 h9 ht0 (strict_implies_holds (show Strict c25 x P V from hf)))
    (fun ht0 ht1 hf => node9 hl hu h0 h1 h2 h3 h4 h9 ht0 ht1 (strict_implies_holds (show Strict c26 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node10 hl hu h0 h1 h2 h3 h4 h9 ht0 ht1 ht2 (strict_implies_holds (show Strict c27 x P V from hf)))

theorem node1 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    (h8:Holds c8 x P V)
    : Covered x P V := by
  exact four_tests (a:=c12) (b:=c13) (c:=c14) (d:=c15)
    (fun ha hb hc hd => checked_word (ds:=[3]) (by decide) ha hb hc hd)
    (fun hf => node5 hl hu h0 h1 h2 h3 h8 (strict_implies_holds (show Strict c16 x P V from hf)))
    (fun ht0 hf => False.elim (strict_farkas (a:=c17) (b:=c2) (c:=c8) (A:=1) (B:=0) (C:=1) (p:=p0) (by decide) (sign0 hl hu) (show Strict c17 x P V from hf) h2 h8))
    (fun ht0 ht1 hf => node6 hl hu h0 h1 h2 h3 h8 ht0 ht1 (strict_implies_holds (show Strict c18 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node7 hl hu h0 h1 h2 h3 h8 ht0 ht1 ht2 (strict_implies_holds (show Strict c19 x P V from hf)))

theorem node0 {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (h0:Holds c0 x P V)
    (h1:Holds c1 x P V)
    (h2:Holds c2 x P V)
    (h3:Holds c3 x P V)
    : Covered x P V := by
  exact four_tests (a:=c4) (b:=c5) (c:=c6) (d:=c7)
    (fun ha hb hc hd => checked_word (ds:=[0]) (by decide) ha hb hc hd)
    (fun hf => node1 hl hu h0 h1 h2 h3 (strict_implies_holds (show Strict c8 x P V from hf)))
    (fun ht0 hf => node2 hl hu h0 h1 h2 h3 ht0 (strict_implies_holds (show Strict c9 x P V from hf)))
    (fun ht0 ht1 hf => node3 hl hu h0 h1 h2 h3 ht0 ht1 (strict_implies_holds (show Strict c10 x P V from hf)))
    (fun ht0 ht1 ht2 hf => node4 hl hu h0 h1 h2 h3 ht0 ht1 ht2 (strict_implies_holds (show Strict c11 x P V from hf)))

end
end ArithmeticTopology.HeightSixBand4
