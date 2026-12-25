import ArithmeticTopology.ActualAttractor
import ArithmeticTopology.AreaObstruction
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Topology

/-! Actual finite iterates of an invariant disk for the consecutive-digit IFS.
All approximation sets are concrete finite unions of similarity-image disks. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology
namespace ArithmeticTopology.IteratedDisks
open ActualAttractor

/-- Apply all actual first-digit similarities. -/
def step (h : ℕ) (z : ℂ) (K : Set ℂ) : Set ℂ :=
  ⋃ i : Fin (h+1), piece h z i '' K

/-- Finite Hutchinson iterates of a closed disk. -/
def disks (h : ℕ) (z : ℂ) (R : ℝ) : ℕ → Set ℂ
  | 0 => closedBall 0 R
  | n+1 => step h z (disks h z R n)

theorem step_mono (h : ℕ) (z : ℂ) {K L : Set ℂ} (hKL : K ⊆ L) :
    step h z K ⊆ step h z L := by
  intro x hx
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,y,hKL hy,rfl⟩

theorem piece_norm_bound (h : ℕ) (z : ℂ) (i : Fin (h+1)) (x : ℂ) :
    ‖piece h z i x‖ ≤ (h : ℝ) + ‖z‖ * ‖x‖ := by
  have hi : (i.val : ℤ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℤ) ≤ i.val := by positivity
  have hd : |digit h i| ≤ (h : ℤ) := by
    apply abs_le.mpr
    dsimp [digit]
    constructor <;> omega
  have hc : ‖(digit h i : ℂ)‖ ≤ (h : ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast hd
  exact (norm_add_le _ _).trans (add_le_add hc (norm_mul z x).le)

theorem piece_distance (h : ℕ) (z : ℂ) (i : Fin (h+1)) (x y : ℂ) :
    dist (piece h z i x) (piece h z i y) = ‖z‖ * dist x y := by
  simp only [piece, dist_eq_norm]
  rw [show (digit h i : ℂ) + z*x - ((digit h i : ℂ) + z*y) = z*(x-y) by ring]
  exact norm_mul _ _

/-- A compact address attractor admits a positive invariant disk. -/
theorem exists_invariant_disk (h : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ R : ℝ, 0 < R ∧ attractor h z ⊆ closedBall 0 R ∧
      (h : ℝ) + ‖z‖ * R ≤ R := by
  obtain ⟨M,hM,hbound⟩ := (attractor_isCompact hz).isBounded.exists_pos_norm_le
  let R := max M ((h : ℝ)/(1-‖z‖)) + 1
  have hMR : M < R := by dsimp [R]; linarith [le_max_left M ((h : ℝ)/(1-‖z‖))]
  have hratio : (h : ℝ)/(1-‖z‖) ≤ R := by
    dsimp [R]; linarith [le_max_right M ((h : ℝ)/(1-‖z‖))]
  refine ⟨R,lt_trans hM hMR,?_,?_⟩
  · intro x hx
    simpa using (hbound x hx).trans hMR.le
  · have hd := (div_le_iff₀ (sub_pos.mpr hz)).mp hratio
    nlinarith

theorem step_closedBall_subset {h : ℕ} {z : ℂ} {R : ℝ}
    (hinv : (h : ℝ) + ‖z‖ * R ≤ R) :
    step h z (closedBall 0 R) ⊆ closedBall 0 R := by
  intro x hx
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
  have hyn : ‖y‖ ≤ R := by simpa using hy
  have hn := (piece_norm_bound h z i y).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hyn (norm_nonneg z)) (h : ℝ))
  simpa using hn.trans hinv

/-- Every finite disk approximation is compact. -/
theorem disks_isCompact (h : ℕ) (z : ℂ) (R : ℝ) (n : ℕ) :
    IsCompact (disks h z R n) := by
  induction n with
  | zero => exact isCompact_closedBall 0 R
  | succ n ih => exact isCompact_iUnion (fun i => ih.image (by unfold piece; fun_prop))

/-- Actual finite disk approximations form a nested sequence. -/
theorem disks_nested {h : ℕ} {z : ℂ} {R : ℝ}
    (hinv : (h : ℝ) + ‖z‖ * R ≤ R) (n : ℕ) :
    disks h z R (n+1) ⊆ disks h z R n := by
  induction n with
  | zero => exact step_closedBall_subset hinv
  | succ n ih => exact step_mono h z ih

/-- Every finite approximation contains the actual address attractor. -/
theorem attractor_subset_disks {h : ℕ} {z : ℂ} {R : ℝ}
    (hz : ‖z‖ < 1) (hR : attractor h z ⊆ closedBall 0 R) (n : ℕ) :
    attractor h z ⊆ disks h z R n := by
  induction n with
  | zero => exact hR
  | succ n ih =>
    intro x hx
    obtain ⟨i,y,hy,rfl⟩ := attractor_self_cover hz hx
    exact mem_iUnion.mpr ⟨i,y,ih hy,rfl⟩

/-- Every finite approximation has a genuine attractor point within a
geometrically decreasing, explicit distance. -/
theorem disks_near_attractor {h : ℕ} {z : ℂ} {R : ℝ}
    (hz : ‖z‖ < 1) (hR : attractor h z ⊆ closedBall 0 R) (n : ℕ)
    {x : ℂ} (hx : x ∈ disks h z R n) :
    ∃ y ∈ attractor h z, dist x y ≤ (2*R) * ‖z‖^n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,hy⟩ := attractor_nonempty h z
    refine ⟨y,hy,?_⟩
    have hxn : ‖x‖ ≤ R := by simpa [disks] using hx
    have hyn : ‖y‖ ≤ R := by simpa using hR hy
    have ht := dist_le_norm_add_norm x y
    simp only [pow_zero, mul_one]
    linarith
  | succ n ih =>
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy,hnear⟩ := ih hu
    refine ⟨piece h z i y,piece_mem_attractor hz i hy,?_⟩
    rw [piece_distance]
    have ht := mul_le_mul_of_nonneg_left hnear (norm_nonneg z)
    simpa only [pow_succ] using (by convert ht using 1; ring)

/-- The concrete finite iterates approach the actual attractor at any desired
closed-thickening scale. Connectedness is deliberately not assumed here. -/
theorem exists_disks_subset_cthickening {h : ℕ} {z : ℂ} {R : ℝ}
    (hz : ‖z‖ < 1) (hR : attractor h z ⊆ closedBall 0 R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, disks h z R n ⊆ cthickening ε (attractor h z) := by
  have ht : Tendsto (fun n : ℕ => (2*R)*‖z‖^n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz) :
      Tendsto (fun n : ℕ => (2*R)*‖z‖^n) atTop (nhds ((2*R)*0)))
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨n,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := disks_near_attractor hz hR n hx
  exact mem_cthickening_of_dist_le x y ε (attractor h z) hy (hxy.trans hn.le)

/-- Every finite disk iterate has positive planar area when z is nonzero. -/
theorem disks_volume_pos (h : ℕ) {z : ℂ} (hz0 : z ≠ 0) {R : ℝ}
    (hR : 0 < R) (n : ℕ) : 0 < volume (disks h z R n) := by
  induction n with
  | zero => exact measure_closedBall_pos volume (0 : ℂ) hR
  | succ n ih =>
    have himage : 0 < volume (piece h z 0 '' disks h z R n) := by
      change 0 < volume ((fun x : ℂ => (digit h 0 : ℂ)+z*x) '' disks h z R n)
      rw [AreaObstruction.volume_affine_image]
      exact ENNReal.mul_pos_iff.mpr
        ⟨ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hz0) 2),ih⟩
    apply himage.trans_le
    apply measure_mono
    exact (subset_iUnion (fun i => piece h z i '' disks h z R n) (0 : Fin (h+1)))

/-- Above the planar area threshold, actual finite approximants have at least
one pair of intersecting first-level pieces. -/
theorem disks_piece_overlap {h : ℕ} {z : ℂ} (hz0 : z ≠ 0) {R : ℝ}
    (hR : 0 < R) (hinv : (h : ℝ) + ‖z‖*R ≤ R)
    (hexp : 1 < ((h+1 : ℕ) : ℝ)*‖z‖^2) (n : ℕ) :
    ∃ i j : Fin (h+1), i ≠ j ∧
      ((piece h z i '' disks h z R n) ∩ (piece h z j '' disks h z R n)).Nonempty := by
  exact AreaObstruction.exists_overlap_of_area_expansion
    (fun i => (digit h i : ℂ)) z (disks_isCompact h z R n)
    (disks_volume_pos h hz0 hR n) (disks_nested hinv n) hexp

/-- Connected consecutive pieces have a connected finite union. The common
adjacent equation is translated to every consecutive pair of actual digits. -/
theorem step_connected_of_adjacent_equation {h : ℕ} {z : ℂ} {K : Set ℂ}
    (hK : IsConnected K)
    (hov : ∃ x ∈ K, ∃ y ∈ K, z*(x-y)=2) : IsConnected (step h z K) := by
  have hc (i : Fin (h+1)) : IsConnected (piece h z i '' K) :=
    hK.image _ (by unfold piece; fun_prop)
  have ha (i : Fin h) :
      ((piece h z i.castSucc '' K) ∩ (piece h z i.succ '' K)).Nonempty := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hov
    refine ⟨piece h z i.castSucc x,⟨x,hx,rfl⟩,y,hy,?_⟩
    simp only [piece, digit, Fin.coe_castSucc, Fin.val_succ, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
    linear_combination -hxy
  let rel : Fin (h+1) → Fin (h+1) → Prop :=
    fun i j => ((piece h z i '' K) ∩ (piece h z j '' K)).Nonempty
  have hpath (i : Fin (h+1)) : Relation.ReflTransGen rel 0 i := by
    induction i using Fin.induction with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih => exact ih.tail (ha i)
  have hsym : Symmetric rel := by
    intro i j hij
    simpa only [rel, inter_comm] using hij
  exact IsConnected.iUnion_of_reflTransGen hc (fun i j =>
    (Relation.ReflTransGen.symmetric hsym (hpath i)).trans (hpath j))

/-- Any two intersecting actual pieces yield an intersection with a positive
integer multiple of the basic translation. -/
theorem piece_overlap_translate_multiple {h : ℕ} {z : ℂ} {K : Set ℂ}
    (hov : ∃ i j : Fin (h+1), i ≠ j ∧
      ((piece h z i '' K) ∩ (piece h z j '' K)).Nonempty) :
    ∃ m : ℕ, 1 ≤ m ∧
      (((fun w : ℂ => z*w) '' K) ∩
        (fun w : ℂ => w+2*(m : ℂ)) '' ((fun w : ℂ => z*w) '' K)).Nonempty := by
  have build (i j : Fin (h+1)) (hij : i.val < j.val)
      (hp : ((piece h z i '' K) ∩ (piece h z j '' K)).Nonempty) :
      ∃ m : ℕ, 1 ≤ m ∧
        (((fun w : ℂ => z*w) '' K) ∩
          (fun w : ℂ => w+2*(m : ℂ)) '' ((fun w : ℂ => z*w) '' K)).Nonempty := by
    obtain ⟨w,⟨x,hx,hxw⟩,⟨y,hy,hyw⟩⟩ := hp
    refine ⟨j.val-i.val,by omega,z*x,⟨x,hx,rfl⟩,z*y,⟨y,hy,rfl⟩,?_⟩
    rw [Nat.cast_sub hij.le]
    have he : piece h z i x = piece h z j y := hxw.trans hyw.symm
    simp only [piece, digit, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast] at he
    linear_combination -he
  obtain ⟨i,j,hne,hij⟩ := hov
  have hneval : i.val ≠ j.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne hneval with hlt | hgt
  · exact build i j hlt hij
  · exact build j i hgt (by simpa only [inter_comm] using hij)

/-- An adjacent overlap of the multiplied set is the exact equation required
for connectedness of the actual consecutive pieces. -/
theorem adjacent_translate_overlap_equation {z : ℂ} {K : Set ℂ}
    (hov : (((fun w : ℂ => z*w) '' K) ∩
      (fun w : ℂ => w+2) '' ((fun w : ℂ => z*w) '' K)).Nonempty) :
    ∃ x ∈ K, ∃ y ∈ K, z*(x-y)=2 := by
  obtain ⟨w,⟨x,hx,hxw⟩,v,⟨y,hy,hyv⟩,hvw⟩ := hov
  refine ⟨x,hx,y,hy,?_⟩
  linear_combination hxw - hyv - hvw

end ArithmeticTopology.IteratedDisks

#print axioms ArithmeticTopology.IteratedDisks.step_mono
#print axioms ArithmeticTopology.IteratedDisks.piece_norm_bound
#print axioms ArithmeticTopology.IteratedDisks.piece_distance
#print axioms ArithmeticTopology.IteratedDisks.exists_invariant_disk
#print axioms ArithmeticTopology.IteratedDisks.step_closedBall_subset
#print axioms ArithmeticTopology.IteratedDisks.disks_isCompact
#print axioms ArithmeticTopology.IteratedDisks.disks_nested
#print axioms ArithmeticTopology.IteratedDisks.attractor_subset_disks
#print axioms ArithmeticTopology.IteratedDisks.disks_near_attractor
#print axioms ArithmeticTopology.IteratedDisks.exists_disks_subset_cthickening
#print axioms ArithmeticTopology.IteratedDisks.disks_volume_pos
#print axioms ArithmeticTopology.IteratedDisks.disks_piece_overlap
#print axioms ArithmeticTopology.IteratedDisks.step_connected_of_adjacent_equation
#print axioms ArithmeticTopology.IteratedDisks.piece_overlap_translate_multiple
#print axioms ArithmeticTopology.IteratedDisks.adjacent_translate_overlap_equation
