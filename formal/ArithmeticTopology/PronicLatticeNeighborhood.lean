import ArithmeticTopology.PronicLatticeObstruction
import Mathlib.Order.Filter.Finite

noncomputable section
open Filter Set
open scoped Topology
namespace ArithmeticTopology.PronicLatticeObstruction
open CentralWords

private theorem continuous_joint_run (ds : List ℤ) :
    Continuous (fun z : ℝ×(ℝ×ℝ) => run z.1 z.2 ds) := by
  induction ds with
  | nil => exact continuous_snd
  | cons d ds ih =>
    change Continuous (fun z : ℝ×(ℝ×ℝ) => run z.1 (step z.1 z.2 d) ds)
    exact ih.comp (f := fun z : ℝ×(ℝ×ℝ) => (z.1,step z.1 z.2 d)) (by unfold step; fun_prop)

/-- Actual V and S traces vary continuously with the real parameter. -/
theorem continuous_trace (ds : List ℤ) :
    Continuous (fun x : ℝ => (run x (1,1) ds).2) ∧
      Continuous (fun x : ℝ => (run x (1,1) ds).1+(run x (1,1) ds).2) := by
  have hc : Continuous (fun x : ℝ => run x (1,1) ds) :=
    (continuous_joint_run ds).comp (f := fun x : ℝ => (x,(1,1))) (by fun_prop)
  exact ⟨hc.snd,hc.fst.add hc.snd⟩

/-- Each fixed admissible word misses the closed trace rectangle on an open
real neighborhood of q. -/
theorem word_eventually_misses {q : ℕ} (hq : 4≤q) (ds : List ℤ)
    (hd : ∀d∈ds, |d|≤((q*(q-1):ℕ):ℤ)) :
    ∀ᶠ x : ℝ in 𝓝 (q:ℝ),
      ¬ (|(run x (1,1) ds).2|≤StripInvariance.tau (q*(q-1)) x x ∧
       |(run x (1,1) ds).1+(run x (1,1) ds).2|≤StripInvariance.sigma (q*(q-1)) x) := by
  have hq0 : (q:ℝ)≠0 := by
    have : (4:ℝ)≤q := by exact_mod_cast hq
    linarith
  have ht : ContinuousAt (fun x : ℝ => StripInvariance.tau (q*(q-1)) x x) (q:ℝ) := by
    unfold StripInvariance.tau
    fun_prop (disch := positivity)
  have hs : ContinuousAt (fun x : ℝ => StripInvariance.sigma (q*(q-1)) x) (q:ℝ) := by
    unfold StripInvariance.sigma
    fun_prop (disch := positivity)
  have hv := (continuous_trace ds).1.abs.continuousAt (x := (q:ℝ))
  have hS := (continuous_trace ds).2.abs.continuousAt (x := (q:ℝ))
  have hn := no_weak_at_integer hq ds hd
  push_neg at hn
  by_cases hh : |(run q (1,1) ds).2|≤StripInvariance.tau (q*(q-1)) q q
  · have he := hs.eventually_lt hS (hn hh)
    filter_upwards [he] with x hx
    exact fun h => not_lt_of_ge h.2 hx
  · have he := ht.eventually_lt hv (lt_of_not_ge hh)
    filter_upwards [he] with x hx
    exact fun h => not_lt_of_ge h.1 hx

private def words (h : ℤ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | n+1 => {[]} ∪ (Finset.Icc (-h) h).biUnion (fun d => (words h n).image (List.cons d))

private theorem mem_words {h : ℤ} {n : ℕ} {ds : List ℤ} :
    ds∈words h n ↔ ds.length≤n ∧ ∀d∈ds, |d|≤h := by
  induction n generalizing ds with
  | zero => cases ds <;> simp [words]
  | succ n ih =>
    cases ds with
    | nil => simp [words]
    | cons d ds =>
      simp only [words,Finset.mem_union,Finset.mem_singleton,List.cons_ne_nil,false_or,
        Finset.mem_biUnion,Finset.mem_Icc,Finset.mem_image,List.cons.injEq,
        List.length_cons,List.forall_mem_cons]
      constructor
      · rintro ⟨e,he,ls,hl,heq,hlq⟩
        subst e; subst ls
        exact ⟨by have := (ih.mp hl).1; omega,abs_le.mpr he,(ih.mp hl).2⟩
      · rintro ⟨hlen,hd,hds⟩
        exact ⟨d,abs_le.mp hd,ds,ih.mpr ⟨by omega,hds⟩,rfl,rfl⟩

/-- One positive left-hand neighborhood simultaneously excludes every
admissible word of length at most L. This includes both zero-length words
and every L, so in particular the manuscript's L≥1 case. -/
theorem bounded_length_misses {q : ℕ} (hq : 4≤q) (L : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x : ℝ, (q:ℝ)-ε<x → x<q →
      ∀ ds : List ℤ, ds.length≤L → (∀d∈ds, |d|≤((q*(q-1):ℕ):ℤ)) →
      ¬ (|(run x (1,1) ds).2|≤StripInvariance.tau (q*(q-1)) x x ∧
       |(run x (1,1) ds).1+(run x (1,1) ds).2|≤StripInvariance.sigma (q*(q-1)) x) := by
  have he : ∀ᶠ x : ℝ in 𝓝 (q:ℝ), ∀ds∈words ((q*(q-1):ℕ):ℤ) L,
      ¬ (|(run x (1,1) ds).2|≤StripInvariance.tau (q*(q-1)) x x ∧
       |(run x (1,1) ds).1+(run x (1,1) ds).2|≤StripInvariance.sigma (q*(q-1)) x) := by
    apply (Finset.eventually_all _).mpr
    intro ds hd
    exact word_eventually_misses hq ds (mem_words.mp hd).2
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro x hx hq' ds hlen hadm
  have hb : x∈Metric.ball (q:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hq')]
    linarith
  exact hball hb ds (mem_words.mpr ⟨hlen,hadm⟩)

end ArithmeticTopology.PronicLatticeObstruction
#print axioms ArithmeticTopology.PronicLatticeObstruction.continuous_trace
#print axioms ArithmeticTopology.PronicLatticeObstruction.word_eventually_misses
#print axioms ArithmeticTopology.PronicLatticeObstruction.bounded_length_misses
