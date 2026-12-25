import ArithmeticTopology.DeepEscapeChecker
import ArithmeticTopology.DoubleZeroPrefix

/-! Arbitrary finite-depth cells reuse the original exact tree checker. -/
namespace ArithmeticTopology.DeepEscapeDoubleZero
open CompactEntryChecker BoundedEscapeChecker SupportCoordinateBounds CorePrefixExclusion DeepEscapeChecker
noncomputable section
private theorem eval_add (p q : Poly) (t : ℝ) :
    evalPoly (addPoly p q) t = evalPoly p t+evalPoly q t := by
  induction p generalizing q with
  | nil => simp [addPoly,evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,evalPoly]
    | cons b q => simp only [addPoly,evalPoly,ih,Rat.cast_add]; ring

private theorem eval_scale (a : ℚ) (p : Poly) (t : ℝ) :
    evalPoly (scalePoly a p) t = (a:ℝ)*evalPoly p t := by
  induction p with
  | nil => simp [scalePoly,evalPoly]
  | cons b p ih => simp only [scalePoly,List.map_cons,evalPoly,Rat.cast_mul] at *; rw [ih]; ring

end

noncomputable section

private theorem eval_localAffine (v0 v1 a b : ℚ) (u : ℝ) :
    evalPoly (localAffine v0 v1 a b) u =
      (v0:ℝ)+((v1:ℝ)-v0)*((a:ℝ)+((b:ℝ)-a)*u) := by
  simp [localAffine,eval_add,eval_scale,evalPoly,mul_comm]

/-- A concrete accepted cell excludes every actual complex parameter on its
closed arc portion, with both signs of the imaginary part covered at once. -/
theorem cellCheck_escapes {h : ℕ} (arc : Arc) (cell : DeepEscapeChecker.Cell)
    (hc : DeepEscapeChecker.cellCheck h arc cell=true) {t : ℝ}
    (htl : (cell.left:ℝ)≤t) (htr : t≤(cell.right:ℝ)) {c : ℂ}
    (hx : c.re=arcX arc t) (hT : c.im^2=arcT arc t) : Escapes h c cell.depth (2*c.re,1) := by
  simp only [DeepEscapeChecker.cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hab,_⟩,htree⟩ := hc
  let u := (t-(cell.left:ℝ))/((cell.right:ℝ)-cell.left)
  obtain ⟨hu0,hu1,he⟩ := BernsteinCertificate.affine_coordinate cell.left cell.right hab t htl htr
  have hcoord : (cell.left:ℝ)+((cell.right:ℝ)-cell.left)*u=t := by
    simpa [BernsteinCertificate.affine,u] using he
  have hxe : evalPoly (DeepEscapeChecker.localPolys arc cell).1 u=c.re := by
    dsimp [DeepEscapeChecker.localPolys]
    rw [eval_localAffine,hcoord,hx]
    rfl
  have hRe : evalPoly (DeepEscapeChecker.localPolys arc cell).2 u=c.re^2+c.im^2 := by
    change evalPoly (addPoly (mulPoly (DeepEscapeChecker.localPolys arc cell).1 (DeepEscapeChecker.localPolys arc cell).1)
      (localAffine arc.T0 arc.T1 cell.left cell.right)) u = _
    rw [eval_add,eval_mul,hxe,eval_localAffine,hcoord,hT]
    dsimp [arcT]
    ring
  have hs := check_sound h (DeepEscapeChecker.localPolys arc cell).1 (DeepEscapeChecker.localPolys arc cell).2 cell.depth cell.tree
    (scalePoly 2 (DeepEscapeChecker.localPolys arc cell).1,[1]) htree (t := u) hu0 hu1 c hxe hRe
  simpa only [eval_scale,Rat.cast_ofNat,evalPoly,Rat.cast_one,mul_zero,add_zero,hxe] using hs

/-- Complete closed cell coverage excludes every genuine real double-zero
series on the arc, including isolated double zeros. -/
theorem checked_arc_no_double_zero {h : ℕ} (arc : Arc) (cells : List DeepEscapeChecker.Cell)
    (hchain : BernsteinCertificate.intervalChainCheck 0 1
      (cells.map (fun cell => (cell.left,cell.right)))=true)
    (hchecks : cells.all (DeepEscapeChecker.cellCheck h arc)=true) {t x : ℝ}
    (ht0 : 0≤t) (ht1 : t≤1) (hx : x=arcX arc t) (hT : 0=arcT arc t)
    (hx1 : 1<x) {d : ℕ→ℤ} (hd : ∀n, |d n|≤(h:ℤ))
    (hv : HasSum (fun n:ℕ=>(d n:ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n:ℕ=>(n+1:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 0) : False := by
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed 0 1 (by norm_num)
    _ hchain t (by simpa using ht0) (by simpa using ht1)
  obtain ⟨cell,hcell,rfl⟩ := List.mem_map.mp hp
  have he := cellCheck_escapes arc cell (List.all_eq_true.mp hchecks cell hcell)
    hpl hpr (c:=(x:ℂ)) (by simpa using hx) (by simpa using hT)
  exact DoubleZeroPrefix.not_escapes hx1 hd hv hw cell.depth (by simpa using he)

end
end ArithmeticTopology.DeepEscapeDoubleZero
#print axioms ArithmeticTopology.DeepEscapeDoubleZero.cellCheck_escapes
#print axioms ArithmeticTopology.DeepEscapeDoubleZero.checked_arc_no_double_zero
