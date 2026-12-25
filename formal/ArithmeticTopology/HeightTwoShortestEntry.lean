import ArithmeticTopology.HeightTwoActualEndpointGap
import ArithmeticTopology.HeightTwoQuantitativeEntry
import ArithmeticTopology.LogarithmicEntryAsymptotic

noncomputable section
namespace ArithmeticTopology.HeightTwoShortestEntry
open CentralWords HeightTwoDiamondTransfer TribonacciParameter

def EntryAtLength (x:ℝ) (k:ℕ) : Prop := ∃ds:List ℤ,
  ds.length=k ∧ HeightTwoDiamond.Admissible ds ∧ diamondSize (run x (1,1) ds)≤1

/-- The least legal word length entering the closed diamond; zero is used
only when no entry exists. -/
def entryLength (x:ℝ) : ℕ := by
  classical
  exact if h:∃k,EntryAtLength x k then Nat.find h else 0

theorem entryLength_spec {x:ℝ} (h:∃k,EntryAtLength x k) :
    EntryAtLength x (entryLength x) := by
  classical
  simpa only [entryLength,dif_pos h] using Nat.find_spec h

theorem entryLength_le {x:ℝ} {k:ℕ} (h:EntryAtLength x k) : entryLength x≤k := by
  classical
  have he : ∃n,EntryAtLength x n := ⟨k,h⟩
  simpa only [entryLength,dif_pos he] using Nat.find_min' he h

theorem entryLength_pos {x:ℝ} (h:∃k,EntryAtLength x k) : 0<entryLength x := by
  obtain ⟨ds,hlen,_,he⟩ := entryLength_spec h
  by_contra hn
  have hz : ds=[] := List.length_eq_zero_iff.mp (by omega)
  subst ds
  norm_num [run,diamondSize,abs_div] at he

/-- The actual shortest diamond-entry length has logarithmic main term and
an explicit log-log error envelope at the exact Tribonacci endpoint. -/
theorem asymptotic : ∃C δ0:ℝ, 0<C ∧ 0<δ0 ∧ δ0<1 ∧ ∀δ:ℝ,
    0<δ → δ<δ0 →
    (∃k,EntryAtLength (rho-δ) k) ∧
    |(entryLength (rho-δ):ℝ)-Real.log (1/δ)/Real.log rho|≤
      C*(1+Real.log (Real.log (1/δ))) := by
  obtain ⟨eps,heps,hgap⟩ := HeightTwoActualEndpointGap.gap
  obtain ⟨η,hη,hη1,hentry⟩ := HeightTwoQuantitativeEntry.near_rho_entry
  have hr : 1<rho := rho_bounds.2.2.1
  have hr0 : 0<rho := by linarith
  have ha : 0<Real.log rho := Real.log_pos hr
  let A : ℝ := (9/80)*rho^3
  have hA : 0<A := by dsimp [A]; positivity
  let b := Real.log A/Real.log rho+6
  obtain ⟨C,hC,hCbound⟩ := LogarithmicEntryAsymptotic.envelope
    (b:=b) (c:=Real.log (20/eps)) ha
  let δ0 := min η (Real.exp (-1))
  have hδ0 : 0<δ0 := lt_min hη (Real.exp_pos _)
  refine ⟨C,δ0,hC,hδ0,lt_of_le_of_lt (min_le_left _ _) hη1,?_⟩
  intro δ hd hd0
  have hdη : δ<η := lt_of_lt_of_le hd0 (min_le_left _ _)
  have hd1 : δ<1 := hdη.trans hη1
  have hdexp : δ<Real.exp (-1) := lt_of_lt_of_le hd0 (min_le_right _ _)
  have hlogδ : Real.log δ≤-1 := by
    simpa only [Real.log_exp] using Real.log_le_log hd hdexp.le
  have hL : 1≤Real.log (1/δ) := by
    rw [Real.log_div one_ne_zero hd.ne',Real.log_one]
    linarith only [hlogδ]
  obtain ⟨ds,hadm,he,hlen⟩ := hentry δ hd hdη
  have heclosed : diamondSize (run (rho-δ) (1,1) ds)≤1 := by
    linarith [HeightTwoQuantitativeEntry.gamma_pos]
  have heword : EntryAtLength (rho-δ) ds.length := ⟨ds,rfl,hadm,heclosed⟩
  have hex : ∃k,EntryAtLength (rho-δ) k := ⟨ds.length,heword⟩
  refine ⟨hex,?_⟩
  have hk : (0:ℝ)<entryLength (rho-δ) := by exact_mod_cast entryLength_pos hex
  apply hCbound _ _ hk hL
  · have hklen : (entryLength (rho-δ):ℝ)≤ds.length := by exact_mod_cast entryLength_le heword
    have hid : Real.log (A/δ)/Real.log rho+6=
        Real.log (1/δ)/Real.log rho+b := by
      rw [Real.log_div hA.ne' hd.ne',Real.log_div one_ne_zero hd.ne',Real.log_one]
      dsimp [b]
      ring
    exact hklen.trans (by simpa only [A,hid] using hlen)
  · obtain ⟨ws,hwlen,hwadm,hwentry⟩ := entryLength_spec hex
    have hlo := HeightTwoEntryLowerBound.lower_bound_of_gap
      (by linarith [rho_bounds.1] : (5:ℝ)/3≤rho)
      (by linarith : 0≤rho-δ) (by linarith : rho-δ<rho)
      heps ws hwadm hwentry (hgap ws hwadm)
    simpa only [sub_sub_cancel,hwlen] using hlo

end ArithmeticTopology.HeightTwoShortestEntry
#print axioms ArithmeticTopology.HeightTwoShortestEntry.entryLength_spec
#print axioms ArithmeticTopology.HeightTwoShortestEntry.entryLength_le
#print axioms ArithmeticTopology.HeightTwoShortestEntry.entryLength_pos
#print axioms ArithmeticTopology.HeightTwoShortestEntry.asymptotic
