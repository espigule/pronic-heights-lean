import ArithmeticTopology.BoundedEscapeChecker

/-! Arbitrary finite-depth cells reuse the original exact tree checker. -/
namespace ArithmeticTopology.DeepEscapeChecker
open CompactEntryChecker BoundedEscapeChecker SupportCoordinateBounds CorePrefixExclusion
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

structure Cell where
  left : ℚ
  right : ℚ
  depth : ℕ
  tree : Tree depth

def localPolys (arc : Arc) (cell : Cell) : Poly×Poly :=
  let x := localAffine arc.x0 arc.x1 cell.left cell.right
  let T := localAffine arc.T0 arc.T1 cell.left cell.right
  (x,addPoly (mulPoly x x) T)

def cellCheck (h : ℕ) (arc : Arc) (cell : Cell) : Bool :=
  let p := localPolys arc cell
  decide (cell.left<cell.right) && positive (addPoly p.1 [-1]) &&
    check h p.1 p.2 cell.depth cell.tree (scalePoly 2 p.1,[1])

noncomputable section

private theorem eval_localAffine (v0 v1 a b : ℚ) (u : ℝ) :
    evalPoly (localAffine v0 v1 a b) u =
      (v0:ℝ)+((v1:ℝ)-v0)*((a:ℝ)+((b:ℝ)-a)*u) := by
  simp [localAffine,eval_add,eval_scale,evalPoly,mul_comm]

/-- A concrete accepted cell excludes every actual complex parameter on its
closed arc portion, with both signs of the imaginary part covered at once. -/
theorem cellCheck_not_mem_core {h : ℕ} (hh : 1≤h) (arc : Arc) (cell : Cell)
    (hc : cellCheck h arc cell=true) {t : ℝ}
    (htl : (cell.left:ℝ)≤t) (htr : t≤(cell.right:ℝ)) {c : ℂ}
    (hx : c.re=arcX arc t) (hT : c.im^2=arcT arc t) : c∉coreClosure (h:ℤ) := by
  simp only [cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hab,hxpos⟩,htree⟩ := hc
  let u := (t-(cell.left:ℝ))/((cell.right:ℝ)-cell.left)
  obtain ⟨hu0,hu1,he⟩ := BernsteinCertificate.affine_coordinate cell.left cell.right hab t htl htr
  have hcoord : (cell.left:ℝ)+((cell.right:ℝ)-cell.left)*u=t := by
    simpa [BernsteinCertificate.affine,u] using he
  have hxe : evalPoly (localPolys arc cell).1 u=c.re := by
    dsimp [localPolys]
    rw [eval_localAffine,hcoord,hx]
    rfl
  have hRe : evalPoly (localPolys arc cell).2 u=c.re^2+c.im^2 := by
    change evalPoly (addPoly (mulPoly (localPolys arc cell).1 (localPolys arc cell).1)
      (localAffine arc.T0 arc.T1 cell.left cell.right)) u = _
    rw [eval_add,eval_mul,hxe,eval_localAffine,hcoord,hT]
    dsimp [arcT]
    ring
  have hp := positive_sound hxpos hu0 hu1
  simp only [eval_add,evalPoly,Rat.cast_neg,Rat.cast_one,mul_zero,add_zero,hxe] at hp
  have hx1 : 1<c.re := by linarith
  apply escapes_not_mem_core hh hx1
  have hs := check_sound h (localPolys arc cell).1 (localPolys arc cell).2 cell.depth cell.tree
    (scalePoly 2 (localPolys arc cell).1,[1]) htree (t := u) hu0 hu1 c hxe hRe
  simpa only [eval_scale,Rat.cast_ofNat,evalPoly,Rat.cast_one,mul_zero,add_zero,hxe] using hs

/-- Exact ordered cell coverage turns all finite checks into exclusion of
the entire closed arc, including joins and real contacts. -/
theorem checked_arc_not_mem_core {h : ℕ} (hh : 1≤h) (arc : Arc) (cells : List Cell)
    (hchain : BernsteinCertificate.intervalChainCheck 0 1
      (cells.map (fun cell => (cell.left,cell.right)))=true)
    (hchecks : cells.all (cellCheck h arc)=true) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=arcX arc t) (hT : c.im^2=arcT arc t) : c∉coreClosure (h:ℤ) := by
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed 0 1 (by norm_num)
    _ hchain t (by simpa using ht0) (by simpa using ht1)
  obtain ⟨cell,hcell,rfl⟩ := List.mem_map.mp hp
  exact cellCheck_not_mem_core hh arc cell (List.all_eq_true.mp hchecks cell hcell) hpl hpr hx hT

end
end ArithmeticTopology.DeepEscapeChecker
