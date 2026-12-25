import ArithmeticTopology.ConcreteSeparatorDepths

noncomputable section
namespace ArithmeticTopology.FiniteEscapeDepths
open CompactEntryChecker BoundedEscapeChecker SupportCoordinateBounds CorePrefixExclusion TreeDepthBounds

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

private theorem eval_localAffine (v0 v1 a b : ℚ) (u : ℝ) :
    evalPoly (localAffine v0 v1 a b) u =
      (v0:ℝ)+((v1:ℝ)-v0)*((a:ℝ)+((b:ℝ)-a)*u) := by
  simp [localAffine,eval_add,eval_scale,evalPoly,mul_comm]


theorem cellCheck_escapes {h : ℕ} (arc : Arc) (cell : DeepEscapeChecker.Cell)
    (hc : DeepEscapeChecker.cellCheck h arc cell=true) {t : ℝ}
    (htl : (cell.left:ℝ)≤t) (htr : t≤(cell.right:ℝ)) {c : ℂ}
    (hx : c.re=arcX arc t) (hT : c.im^2=arcT arc t) : 1<c.re ∧ CorePrefixExclusion.Escapes h c cell.depth (2*c.re,1) := by
  simp only [DeepEscapeChecker.cellCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hab,hxpos⟩,htree⟩ := hc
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
  have hp := positive_sound hxpos hu0 hu1
  simp only [eval_add,evalPoly,Rat.cast_neg,Rat.cast_one,mul_zero,add_zero,hxe] at hp
  have hx1 : 1<c.re := by linarith
  refine ⟨hx1,?_⟩
  have hs := check_sound h (DeepEscapeChecker.localPolys arc cell).1 (DeepEscapeChecker.localPolys arc cell).2 cell.depth cell.tree
    (scalePoly 2 (DeepEscapeChecker.localPolys arc cell).1,[1]) htree (t := u) hu0 hu1 c hxe hRe
  simpa only [eval_scale,Rat.cast_ofNat,evalPoly,Rat.cast_one,mul_zero,add_zero,hxe] using hs


theorem checked_arc_escapes {h bound : ℕ} (arc : Arc) (cells : List DeepEscapeChecker.Cell)
    (hchain : BernsteinCertificate.intervalChainCheck 0 1
      (cells.map (fun cell => (cell.left,cell.right)))=true)
    (hchecks : cells.all (DeepEscapeChecker.cellCheck h arc)=true)
    (hdepth : indicesCheck bound cells=true) {t : ℝ} (ht : t∈Set.Icc 0 1)
    {c : ℂ} (hx : c.re=arcX arc t) (hT : c.im^2=arcT arc t) :
    ∃N≤bound,1<c.re ∧ Escapes h c N (2*c.re,1) := by
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed 0 1 (by norm_num)
    _ hchain t (by simpa using ht.1) (by simpa using ht.2)
  obtain ⟨cell,hcell,rfl⟩ := List.mem_map.mp hp
  refine ⟨cell.depth,of_decide_eq_true (List.all_eq_true.mp hdepth cell hcell),?_⟩
  exact cellCheck_escapes arc cell (List.all_eq_true.mp hchecks cell hcell) hpl hpr hx hT

def deepen (cell : BoundedEscapeChecker.Cell) : DeepEscapeChecker.Cell :=
  ⟨cell.left,cell.right,6,cell.tree⟩

theorem bounded_cellCheck_escapes {h : ℕ} (arc : Arc) (cell : BoundedEscapeChecker.Cell)
    (hc : BoundedEscapeChecker.cellCheck h arc cell=true) {t : ℝ}
    (htl : (cell.left:ℝ)≤t) (htr : t≤(cell.right:ℝ)) {c : ℂ}
    (hx : c.re=arcX arc t) (hT : c.im^2=arcT arc t) :
    1<c.re ∧ Escapes h c 6 (2*c.re,1) :=
  cellCheck_escapes arc (deepen cell) hc htl htr hx hT

theorem bounded_checked_arc_escapes {h : ℕ} (arc : Arc) (cells : List BoundedEscapeChecker.Cell)
    (hchain : BernsteinCertificate.intervalChainCheck 0 1
      (cells.map (fun cell => (cell.left,cell.right)))=true)
    (hchecks : cells.all (BoundedEscapeChecker.cellCheck h arc)=true)
    {t : ℝ} (ht : t∈Set.Icc 0 1) {c : ℂ}
    (hx : c.re=arcX arc t) (hT : c.im^2=arcT arc t) :
    1<c.re ∧ Escapes h c 6 (2*c.re,1) := by
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed 0 1 (by norm_num)
    _ hchain t (by simpa using ht.1) (by simpa using ht.2)
  obtain ⟨cell,hcell,rfl⟩ := List.mem_map.mp hp
  exact bounded_cellCheck_escapes arc cell (List.all_eq_true.mp hchecks cell hcell) hpl hpr hx hT

theorem exit_mono_height {h H : ℕ} (hh : h≤H) {c : ℂ} {s : ℝ×ℝ}
    (he : Exit H c s) : Exit h c s := by
  have hr : (h:ℝ)≤H := by exact_mod_cast hh
  rcases he with hV|hS
  · exact Or.inl (hr.trans_lt hV)
  · exact Or.inr ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt hS)

theorem escapes_mono_height {h H : ℕ} (hh : h≤H) {c : ℂ} {N : ℕ} {s : ℝ×ℝ}
    (he : Escapes H c N s) : Escapes h c N s := by
  induction N generalizing s with
  | zero => exact exit_mono_height hh he
  | succ N ih =>
    rcases he with he|he
    · exact Or.inl (exit_mono_height hh he)
    · right
      intro d
      have hz : (h:ℤ)≤H := by exact_mod_cast hh
      let d' : FinitePrefixExclusion.Digit H :=
        ⟨d.val,⟨by linarith [d.property.1],by linarith [d.property.2]⟩⟩
      exact ih (he d')

end ArithmeticTopology.FiniteEscapeDepths
