import ArithmeticTopology.CorePrefixExclusion
import ArithmeticTopology.CompactEntryChecker

/-! Exact shifted-power checking of complete S,V exclusion trees. -/

namespace ArithmeticTopology.BoundedEscapeChecker
open CompactEntryChecker SupportCoordinateBounds CorePrefixExclusion
abbrev Poly := List ℚ
abbrev PolyState := Poly × Poly

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | a::p,q => addPoly (scalePoly a q) (0::mulPoly p q)

def Hpoly (x : Poly) : Poly := mulPoly (addPoly x [-1]) (addPoly x [-1])

def stepPoly (x R : Poly) (s : PolyState) (d : ℤ) : PolyState :=
  let v := addPoly s.1 [-(d:ℚ)]
  (addPoly (scalePoly 2 (mulPoly x v)) (scalePoly (-1) (mulPoly R s.2)),v)

def guard (h : ℕ) (x : Poly) (s : PolyState) (j : Fin 4) : Poly :=
  let H := Hpoly x
  let V := mulPoly s.2 H
  let S := mulPoly s.1 H
  let B := scalePoly (h:ℚ) (addPoly H [1])
  match j.val with
  | 0 => addPoly V [-(h:ℚ)]
  | 1 => addPoly (scalePoly (-1) V) [-(h:ℚ)]
  | 2 => addPoly S (scalePoly (-1) B)
  | _ => addPoly (scalePoly (-1) S) (scalePoly (-1) B)

def lowerGuard (h : ℕ) (x : Poly) (s : PolyState) (lo : ℤ) : Poly :=
  addPoly (mulPoly (addPoly s.1 [1-(lo:ℚ)]) (Hpoly x)) [-(h:ℚ)]

def upperGuard (h : ℕ) (x : Poly) (s : PolyState) (up : ℤ) : Poly :=
  addPoly (mulPoly (addPoly (scalePoly (-1) s.1) [(up:ℚ)]) (Hpoly x)) [-(h:ℚ)]

def positive (p : Poly) : Bool := decide (0 < (enclosure p).1)

/-- Branch children are indexed by every consecutive integer from lo. -/
inductive Tree : ℕ → Type
  | leaf {N : ℕ} (exit : Fin 4) : Tree N
  | branch {N : ℕ} (lo : ℤ) (count : ℕ) (children : Fin count → Tree N) : Tree (N+1)

def check (h : ℕ) (x R : Poly) : (N : ℕ) → Tree N → PolyState → Bool
  | _, .leaf j, s => positive (guard h x s j)
  | N+1, .branch lo count children, s =>
      (decide (lo ≤ -(h:ℤ)) || positive (lowerGuard h x s lo)) &&
      (decide ((h:ℤ) < lo+(count:ℤ)) || positive (upperGuard h x s (lo+count))) &&
      (List.finRange count).all (fun i => check h x R N (children i) (stepPoly x R s (lo+i.val)))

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

theorem eval_mul (p q : Poly) (t : ℝ) :
    evalPoly (mulPoly p q) t = evalPoly p t*evalPoly q t := by
  induction p with
  | nil => simp [mulPoly,evalPoly]
  | cons a p ih => simp only [mulPoly,eval_add,eval_scale,evalPoly,Rat.cast_zero,zero_add,ih]; ring

private theorem eval_H (x : Poly) (t : ℝ) : evalPoly (Hpoly x) t = (evalPoly x t-1)^2 := by
  simp [Hpoly,eval_mul,eval_add,evalPoly]
  ring

theorem eval_step (x R : Poly) (s : PolyState) (d : ℤ) (t : ℝ) (c : ℂ)
    (hx : evalPoly x t=c.re) (hR : evalPoly R t=c.re^2+c.im^2) :
    (evalPoly (stepPoly x R s d).1 t,evalPoly (stepPoly x R s d).2 t) =
      SupportCoordinateBounds.step c d (evalPoly s.1 t,evalPoly s.2 t) := by
  ext <;> simp [stepPoly,SupportCoordinateBounds.step,eval_add,eval_scale,eval_mul,evalPoly,hx,hR] <;> ring

theorem positive_sound {p : Poly} (hp : positive p=true) {t : ℝ}
    (ht0 : 0≤t) (ht1 : t≤1) : 0<evalPoly p t := by
  have hc : (0:ℝ)<(enclosure p).1 := by exact_mod_cast (of_decide_eq_true hp)
  exact hc.trans_le (enclosure_sound p ht0 ht1).1

private theorem eval_lower (h : ℕ) (x : Poly) (s : PolyState) (lo : ℤ) (t : ℝ) :
    evalPoly (lowerGuard h x s lo) t =
      (evalPoly s.1 t-((lo:ℝ)-1))*(evalPoly x t-1)^2-h := by
  simp [lowerGuard,eval_add,eval_mul,eval_H,evalPoly]
  ring

private theorem eval_upper (h : ℕ) (x : Poly) (s : PolyState) (up : ℤ) (t : ℝ) :
    evalPoly (upperGuard h x s up) t =
      ((up:ℝ)-evalPoly s.1 t)*(evalPoly x t-1)^2-h := by
  simp [upperGuard,eval_add,eval_mul,eval_scale,eval_H,evalPoly]
  ring

theorem exit_of_guard {h : ℕ} {x : Poly} {s : PolyState} {j : Fin 4} {t : ℝ} {c : ℂ}
    (hx : evalPoly x t=c.re) (hg : 0<evalPoly (guard h x s j) t) :
    Exit h c (evalPoly s.1 t,evalPoly s.2 t) := by
  have hH := sq_nonneg (c.re-1)
  have hvp := mul_le_mul_of_nonneg_right (le_abs_self (evalPoly s.2 t)) hH
  have hvn := mul_le_mul_of_nonneg_right (neg_le_abs (evalPoly s.2 t)) hH
  have hsp := mul_le_mul_of_nonneg_right (le_abs_self (evalPoly s.1 t)) hH
  have hsn := mul_le_mul_of_nonneg_right (neg_le_abs (evalPoly s.1 t)) hH
  fin_cases j <;> simp [guard,eval_add,eval_mul,eval_scale,eval_H,evalPoly,hx] at hg
  · left; dsimp; linarith
  · left; dsimp; linarith
  · right; dsimp; linarith
  · right; dsimp; linarith

theorem exit_escapes {h : ℕ} {c : ℂ} {s : ℝ×ℝ} (he : Exit h c s) (N : ℕ) :
    Escapes h c N s := by
  cases N with
  | zero => exact he
  | succ N => exact Or.inl he

/-- The exact checker reconstructs every state polynomial and covers all
integer digits, including those pruned outside a certified consecutive range. -/
theorem check_sound (h : ℕ) (x R : Poly) (N : ℕ) (tree : Tree N) (s : PolyState)
    (hc : check h x R N tree s=true) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    (c : ℂ) (hx : evalPoly x t=c.re) (hR : evalPoly R t=c.re^2+c.im^2) :
    Escapes h c N (evalPoly s.1 t,evalPoly s.2 t) := by
  induction N generalizing s with
  | zero =>
    cases tree with
    | leaf j => exact exit_of_guard hx (positive_sound hc ht0 ht1)
  | succ N ih =>
    cases tree with
    | leaf j => exact exit_escapes (exit_of_guard hx (positive_sound hc ht0 ht1)) (N+1)
    | branch lo count children =>
      simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨hl,hu⟩,hchildren⟩ := hc
      right
      intro d
      by_cases hdl : d.val<lo
      · rcases hl with hl|hl
        · have hd := d.property.1
          omega
        · have hp := positive_sound hl ht0 ht1
          rw [eval_lower,hx] at hp
          have hd : (d.val:ℝ)≤(lo:ℝ)-1 := by exact_mod_cast (show d.val≤lo-1 by omega)
          have hm := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (c.re-1))
          have ha := mul_le_mul_of_nonneg_right (le_abs_self (evalPoly s.1 t-(d.val:ℝ))) (sq_nonneg (c.re-1))
          apply exit_escapes (N := N)
          left
          dsimp [SupportCoordinateBounds.step]
          nlinarith
      by_cases hdu : lo+(count:ℤ)≤d.val
      · rcases hu with hu|hu
        · have hd := d.property.2
          omega
        · have hp := positive_sound hu ht0 ht1
          rw [eval_upper,hx] at hp
          have hd : (lo:ℝ)+(count:ℝ)≤(d.val:ℝ) := by exact_mod_cast hdu
          have hm := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (c.re-1))
          have ha := mul_le_mul_of_nonneg_right (neg_le_abs (evalPoly s.1 t-(d.val:ℝ))) (sq_nonneg (c.re-1))
          apply exit_escapes (N := N)
          left
          dsimp [SupportCoordinateBounds.step]
          push_cast at hp
          nlinarith
      let i : Fin count := ⟨(d.val-lo).toNat,by omega⟩
      have hi : lo+(i.val:ℤ)=d.val := by dsimp [i]; omega
      have ht := List.all_eq_true.mp hchildren i (by simp)
      have he := ih (children i) (stepPoly x R s (lo+i.val)) ht
      rw [eval_step x R s (lo+i.val) t c hx hR,hi] at he
      exact he

end

structure Arc where
  x0 : ℚ
  x1 : ℚ
  T0 : ℚ
  T1 : ℚ

structure Cell where
  left : ℚ
  right : ℚ
  tree : Tree 6

def localAffine (v0 v1 a b : ℚ) : Poly :=
  addPoly [v0] (scalePoly (v1-v0) [a,b-a])

def localPolys (arc : Arc) (cell : Cell) : Poly×Poly :=
  let x := localAffine arc.x0 arc.x1 cell.left cell.right
  let T := localAffine arc.T0 arc.T1 cell.left cell.right
  (x,addPoly (mulPoly x x) T)

def cellCheck (h : ℕ) (arc : Arc) (cell : Cell) : Bool :=
  let p := localPolys arc cell
  decide (cell.left<cell.right) && positive (addPoly p.1 [-1]) &&
    check h p.1 p.2 6 cell.tree (scalePoly 2 p.1,[1])

noncomputable section

def arcX (arc : Arc) (t : ℝ) : ℝ := arc.x0+((arc.x1:ℝ)-arc.x0)*t
def arcT (arc : Arc) (t : ℝ) : ℝ := arc.T0+((arc.T1:ℝ)-arc.T0)*t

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
  have hs := check_sound h (localPolys arc cell).1 (localPolys arc cell).2 6 cell.tree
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
end ArithmeticTopology.BoundedEscapeChecker
