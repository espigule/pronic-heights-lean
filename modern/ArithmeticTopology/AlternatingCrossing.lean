import ArithmeticTopology.ContinuumCrossing
import Mathlib.Analysis.Normed.Module.Convex

/-! Alternating anchors on one rectangle edge force planar intersection.
The proof adds explicit exterior corridors and uses the already proved
opposite-side crossing theorem. No Jordan-curve or separation axiom is used. -/
noncomputable section
open Set
namespace ArithmeticTopology.AlternatingCrossing

private theorem rectangle_connected {p q : ℝ × ℝ} (hpq : p ≤ q) :
    IsConnected (Icc p q) := by
  rw [Icc_prod_eq]
  exact (isConnected_Icc hpq.1).prod (isConnected_Icc hpq.2)

/-- Two compact connected sets in a rectangle intersect when their four
anchors alternate along the top edge. -/
theorem continua_interleave_on_top {K L : Set (ℝ × ℝ)} {A B C D a b c d : ℝ}
    (hKc : IsCompact K) (hLc : IsCompact L) (hK : IsConnected K) (hL : IsConnected L)
    (hKR : K ⊆ Icc (A,C) (B,D)) (hLR : L ⊆ Icc (A,C) (B,D))
    (haK : (a,D) ∈ K) (hcK : (c,D) ∈ K)
    (hbL : (b,D) ∈ L) (hdL : (d,D) ∈ L)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : (K ∩ L).Nonempty := by
  have hAa : A ≤ a := (hKR haK).1.1
  have hdB : d ≤ B := (hLR hdL).2.1
  have hCD : C ≤ D := (hKR haK).1.2
  let Va := Icc (a,D) (a,D+2)
  let Vc := Icc (c,D) (c,D+2)
  let Ha := Icc (A-1,D+2) (a,D+2)
  let Hc := Icc (c,D+2) (B+1,D+2)
  let Vb := Icc (b,D) (b,D+3)
  let Vd := Icc (d,D) (d,D+1)
  let Hd := Icc (d,D+1) (B+1,D+1)
  let Vr := Icc (B+1,C-1) (B+1,D+1)
  let Kbig := K ∪ (Va ∪ (Vc ∪ (Ha ∪ Hc)))
  let Lbig := L ∪ (Vb ∪ (Vd ∪ (Hd ∪ Vr)))
  have ha0 : (a,D) ∈ Va := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have ha1 : (a,D+2) ∈ Va := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hc0 : (c,D) ∈ Vc := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hc1 : (c,D+2) ∈ Vc := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hHa0 : (A-1,D+2) ∈ Ha := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hHa1 : (a,D+2) ∈ Ha := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hHc0 : (c,D+2) ∈ Hc := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hHc1 : (B+1,D+2) ∈ Hc := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hb0 : (b,D) ∈ Vb := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hb1 : (b,D+3) ∈ Vb := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hd0 : (d,D) ∈ Vd := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hd1 : (d,D+1) ∈ Vd := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hHd0 : (d,D+1) ∈ Hd := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hHd1 : (B+1,D+1) ∈ Hd := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hr0 : (B+1,C-1) ∈ Vr := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hr1 : (B+1,D+1) ∈ Vr := by constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hVa : IsConnected Va := rectangle_connected (by constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith))
  have hVc : IsConnected Vc := rectangle_connected (by constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith))
  have hHa : IsConnected Ha := rectangle_connected (by constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith))
  have hHc : IsConnected Hc := rectangle_connected (by constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith))
  have hVb : IsConnected Vb := rectangle_connected (by constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith))
  have hVd : IsConnected Vd := rectangle_connected (by constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith))
  have hHd : IsConnected Hd := rectangle_connected (by constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith))
  have hVr : IsConnected Vr := rectangle_connected (by constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith))
  have hKbig : IsConnected Kbig := by
    have h1 := IsConnected.union ⟨(a,D),haK,ha0⟩ hK hVa
    have h2 := IsConnected.union ⟨(c,D),Or.inl hcK,hc0⟩ h1 hVc
    have h3 := IsConnected.union ⟨(a,D+2),Or.inl (Or.inr ha1),hHa1⟩ h2 hHa
    have h4 := IsConnected.union ⟨(c,D+2),Or.inl (Or.inr hc1),hHc0⟩ h3 hHc
    simpa only [Kbig,union_assoc] using h4
  have hLbig : IsConnected Lbig := by
    have h1 := IsConnected.union ⟨(b,D),hbL,hb0⟩ hL hVb
    have h2 := IsConnected.union ⟨(d,D),Or.inl hdL,hd0⟩ h1 hVd
    have h3 := IsConnected.union ⟨(d,D+1),Or.inr hd1,hHd0⟩ h2 hHd
    have h4 := IsConnected.union ⟨(B+1,D+1),Or.inr hHd1,hr1⟩ h3 hVr
    simpa only [Lbig,union_assoc] using h4
  have hKbigc : IsCompact Kbig :=
    hKc.union (isCompact_Icc.union (isCompact_Icc.union (isCompact_Icc.union isCompact_Icc)))
  have hLbigc : IsCompact Lbig :=
    hLc.union (isCompact_Icc.union (isCompact_Icc.union (isCompact_Icc.union isCompact_Icc)))
  have hKbigR : Kbig ⊆ Icc (A-1,C-1) (B+1,D+3) := by
    intro z hz
    rcases hz with hz | hz | hz | hz | hz
    · have hh := hKR hz
      rcases hh with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
    all_goals
      rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hLbigR : Lbig ⊆ Icc (A-1,C-1) (B+1,D+3) := by
    intro z hz
    rcases hz with hz | hz | hz | hz | hz
    · have hh := hLR hz
      rcases hh with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
    all_goals
      rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      constructor <;> constructor <;> ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  have hleft : ∃ z ∈ Kbig, z.1 = A-1 :=
    ⟨(A-1,D+2),Or.inr (Or.inr (Or.inr (Or.inl hHa0))),rfl⟩
  have hright : ∃ z ∈ Kbig, z.1 = B+1 :=
    ⟨(B+1,D+2),Or.inr (Or.inr (Or.inr (Or.inr hHc1))),rfl⟩
  have hbottom : ∃ z ∈ Lbig, z.2 = C-1 :=
    ⟨(B+1,C-1),Or.inr (Or.inr (Or.inr (Or.inr hr0))),rfl⟩
  have htop : ∃ z ∈ Lbig, z.2 = D+3 :=
    ⟨(b,D+3),Or.inr (Or.inl hb1),rfl⟩
  obtain ⟨z,hzK,hzL⟩ := ContinuumCrossing.continua_cross_in_rectangle
    hKbigc hLbigc hKbig hLbig hKbigR hLbigR hleft hright hbottom htop
  have hLsummary : z ∈ L ∨ (z.1=b ∧ D≤z.2) ∨ (d≤z.1 ∧ z.2≤D+1) := by
    rcases hzL with hz | hz | hz | hz | hz
    · exact Or.inl hz
    · rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact Or.inr (Or.inl ⟨by ((try simp only [Prod.fst, Prod.snd] at *); linarith),h2⟩)
    all_goals
      rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact Or.inr (Or.inr ⟨by ((try simp only [Prod.fst, Prod.snd] at *); linarith),by ((try simp only [Prod.fst, Prod.snd] at *); linarith)⟩)
  have hvertical (e : ℝ) (heK : (e,D) ∈ K) (heb : e ≠ b) (hed : e < d)
      (hz : z ∈ Icc (e,D) (e,D+2)) : z ∈ K := by
    rcases hz with ⟨⟨hx0,hy0⟩,⟨hx1,hy1⟩⟩
    rcases hLsummary with hzL | hb | hd
    · have hyD := (hLR hzL).2.2
      have heq : z=(e,D) := Prod.ext (by ((try simp only [Prod.fst, Prod.snd] at *); linarith)) (by ((try simp only [Prod.fst, Prod.snd] at *); linarith))
      simpa only [heq] using heK
    · exact (heb (by ((try simp only [Prod.fst, Prod.snd] at *); linarith [hb.1]))).elim
    · ((try simp only [Prod.fst, Prod.snd] at *); linarith [hd.1])
  have hhigh (hy : z.2=D+2) (hx : z.1 ≠ b) : False := by
    rcases hLsummary with hzL | hb | hd
    · have hh := (hLR hzL).2.2
      ((try simp only [Prod.fst, Prod.snd] at *); linarith)
    · exact hx hb.1
    · ((try simp only [Prod.fst, Prod.snd] at *); linarith [hd.2])
  have hzK' : z ∈ K := by
    rcases hzK with hz | hz | hz | hz | hz
    · exact hz
    · exact hvertical a haK (ne_of_lt hab) (hab.trans (hbc.trans hcd)) hz
    · exact hvertical c hcK (ne_of_gt hbc) hcd hz
    · rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact (hhigh (by ((try simp only [Prod.fst, Prod.snd] at *); linarith)) (by intro he; ((try simp only [Prod.fst, Prod.snd] at *); linarith))).elim
    · rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact (hhigh (by ((try simp only [Prod.fst, Prod.snd] at *); linarith)) (by intro he; ((try simp only [Prod.fst, Prod.snd] at *); linarith))).elim
  have hzL' : z ∈ L := by
    have hyD := (hKR hzK').2.2
    have hxB := (hKR hzK').2.1
    rcases hzL with hz | hz | hz | hz | hz
    · exact hz
    · rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      have heq : z=(b,D) := Prod.ext (by ((try simp only [Prod.fst, Prod.snd] at *); linarith)) (by ((try simp only [Prod.fst, Prod.snd] at *); linarith))
      simpa only [heq] using hbL
    · rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      have heq : z=(d,D) := Prod.ext (by ((try simp only [Prod.fst, Prod.snd] at *); linarith)) (by ((try simp only [Prod.fst, Prod.snd] at *); linarith))
      simpa only [heq] using hdL
    · rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      ((try simp only [Prod.fst, Prod.snd] at *); linarith)
    · rcases hz with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      ((try simp only [Prod.fst, Prod.snd] at *); linarith)
  exact ⟨z,hzK',hzL'⟩

/-- Continuous paths with alternating top-edge endpoints must meet. -/
theorem paths_interleave_on_top {A B C D a b c d : ℝ}
    (p q : PlanarCrossing.Interval → ℝ × ℝ) (hp : Continuous p) (hq : Continuous q)
    (hpbox : ∀ t, p t ∈ Icc (A,C) (B,D))
    (hqbox : ∀ t, q t ∈ Icc (A,C) (B,D))
    (hp0 : p PlanarCrossing.intervalZero = (a,D))
    (hp1 : p PlanarCrossing.intervalOne = (c,D))
    (hq0 : q PlanarCrossing.intervalZero = (b,D))
    (hq1 : q PlanarCrossing.intervalOne = (d,D))
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ s t : PlanarCrossing.Interval, p s = q t := by
  obtain ⟨z,⟨s,hs⟩,⟨t,ht⟩⟩ := continua_interleave_on_top
    (isCompact_range hp) (isCompact_range hq) (isConnected_range hp) (isConnected_range hq)
    (fun _ ⟨t,he⟩ => he ▸ hpbox t) (fun _ ⟨t,he⟩ => he ▸ hqbox t)
    ⟨_,hp0⟩ ⟨_,hp1⟩ ⟨_,hq0⟩ ⟨_,hq1⟩ hab hbc hcd
  exact ⟨s,t,hs.trans ht.symm⟩

end ArithmeticTopology.AlternatingCrossing
