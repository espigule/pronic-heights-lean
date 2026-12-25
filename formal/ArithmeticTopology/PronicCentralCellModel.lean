import ArithmeticTopology.PronicCentralCells
import ArithmeticTopology.PronicRError
import ArithmeticTopology.PronicTranslatedWords
import ArithmeticTopology.PronicScaleComparison

noncomputable section
namespace ArithmeticTopology.PronicCentralCellModel
open PronicCentralCells PronicFixedCells PronicRError PronicTranslatedWords PronicCentralWords

theorem evolve_parameters (q : ℝ) (ds : List ℝ) (c : Cell) :
    (evolve q ds c).slope=q^ds.length*c.slope ∧ (evolve q ds c).eta=c.eta := by
  induction ds generalizing c with
  | nil => simp [evolve]
  | cons d ds ih =>
    simp only [evolve,List.foldl_cons] at *
    obtain ⟨hs,he⟩ := ih (traceStep q d c)
    refine ⟨?_,he⟩
    rw [hs]
    simp only [traceStep,List.length_cons,pow_succ]
    ring

theorem basePhi_coordinates (q k : ℤ) (T eta : ℝ) (hq : (q:ℝ)-1≠0) (hq0 : (q:ℝ)≠0) :
    (translate (k:ℝ) (limitR q 0 T)).2=(basePhi q k eta).v-(basePhi q k eta).slope*T ∧
    (translate (k:ℝ) (limitR q 0 T)).1+(translate (k:ℝ) (limitR q 0 T)).2=
      (basePhi q k eta).s-(basePhi q k eta).slope*T := by
  dsimp only [translate,limitR,basePhi,g]
  simp only [PronicParabolicWords.h,Int.cast_mul,Int.cast_sub,Int.cast_one,pow_one,Nat.zero_add]
  constructor <;> field_simp [hq,hq0] <;> ring

theorem depthScale_eq {q : ℝ} {m : ℕ} (hm : 2≤m) :
    depthScale q m=1/(2*(q-1/2)^(m-1)) := by
  have he : m-1=(m-2)+1 := by omega
  have hq : 2*q-1=2*(q-1/2) := by ring
  have hp : (2:ℝ)^(m-1)=2^(m-2)*2 := by rw [he,pow_succ]
  have hd : (2*q-1)^(m-1)=2^(m-2)*(2*(q-1/2)^(m-1)) := by
    rw [hq,mul_pow,hp]
    ring
  unfold depthScale
  rw [hd]
  have h2 : (2:ℝ)^(m-2)≠0 := by positivity
  simpa only [mul_one] using mul_div_mul_left (1:ℝ) (2*(q-1/2)^(m-1)) h2

theorem P_allowance_decreases {q : ℝ} (hq : 4≤q) {n m : ℕ} (hn : 2≤n) (hnm : n≤m) :
    (5*(1+(m:ℝ)/13)+13)/(2*(q-1/2)^(m-1))≤etaP q n := by
  unfold etaP
  rw [depthScale_eq hn]
  have hh := PronicScaleComparison.affine_depth_bound (ρ:=q-1/2) (A:=18) (B:=5/13)
    (by linarith) (by norm_num) (by norm_num) (by omega : 1≤n) hnm
  convert hh using 1 <;> ring

theorem Phi_allowance_decreases {q : ℝ} (hq : 4≤q) {n m : ℕ} (hn : 2≤n) (hnm : n≤m) :
    (5*(m:ℝ)+23)/(2*(q-1/2)^(m-1))≤q*etaPhi q n := by
  unfold etaPhi
  rw [depthScale_eq hn]
  have hq0 : q≠0 := by linarith
  have hh := PronicScaleComparison.affine_depth_bound (ρ:=q-1/2) (A:=23) (B:=5)
    (by linarith) (by norm_num) (by norm_num) (by omega : 1≤n) hnm
  rw [mul_div_cancel₀ _ hq0]
  convert hh using 1 <;> ring

end ArithmeticTopology.PronicCentralCellModel
#print axioms ArithmeticTopology.PronicCentralCellModel.evolve_parameters
#print axioms ArithmeticTopology.PronicCentralCellModel.basePhi_coordinates
#print axioms ArithmeticTopology.PronicCentralCellModel.depthScale_eq
#print axioms ArithmeticTopology.PronicCentralCellModel.P_allowance_decreases
#print axioms ArithmeticTopology.PronicCentralCellModel.Phi_allowance_decreases
