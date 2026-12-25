import ArithmeticTopology.PronicCompactInterior
import ArithmeticTopology.PronicTerminalInterior
import ArithmeticTopology.PronicBulkJoin
import ArithmeticTopology.PronicTraceAssembly

/-! The exact real trace and connectedness of every pronic core with q>=4,
assembled from actual finite-word and all-scale terminal capture. -/
noncomputable section
open Set
namespace ArithmeticTopology.PronicClassification

theorem exterior_interior {q : ℕ} (hq : 4≤q) {x : ℝ} (hx : 1<x) (hxq : x<(q:ℝ)) :
    (x:ℂ)∈interior (coreClosure ((q:ℤ)*((q:ℤ)-1))) := by
  have hqZ : (4:ℤ)≤q := by exact_mod_cast hq
  by_cases hb : x≤(q:ℝ)-1/(q:ℝ)
  · have hc := PronicBulkJoin.one_to_bulk_mem_interior_core (by omega : 3≤q) hx hb
    have he : ((PronicBulk.height q:ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1) := by
      simp only [PronicBulk.height,Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    simpa only [he] using hc
  by_cases ht : x≤(q:ℝ)-1/(q:ℝ)^3
  · exact PronicCompactInterior.interior hqZ hx (by simpa using hxq)
      (by exact le_of_lt (lt_of_not_ge hb)) (by simpa using ht)
  · exact PronicTerminalInterior.interior hqZ
      (by exact le_of_lt (lt_of_not_ge ht)) (by simpa using hxq)

theorem positive_core_interval {q : ℕ} (hq : 4≤q) {x : ℝ}
    (hl : (q:ℝ)⁻¹≤x) (hr : x≤q) :
    (x:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1)) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  exact PronicTraceAssembly.positive_interval (by linarith : 1<(q:ℝ))
    (fun _ h0 h1 => interior_subset (exterior_interior hq h0 h1)) hl hr

theorem real_core_iff {q : ℕ} (hq : 4≤q) {x : ℝ} :
    (x:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1)) ↔ (q:ℝ)⁻¹≤|x| ∧ |x|≤q :=
  PronicTraceAssembly.real_core_iff hq
    (fun _ h0 h1 => interior_subset (exterior_interior hq h0 h1))

theorem core_connected {q : ℕ} (hq : 4≤q) :
    IsConnected (coreClosure ((q:ℤ)*((q:ℤ)-1))) :=
  PronicTraceAssembly.connected hq
    (fun _ h0 h1 => interior_subset (exterior_interior hq h0 h1))

end ArithmeticTopology.PronicClassification
#print axioms ArithmeticTopology.PronicClassification.exterior_interior
#print axioms ArithmeticTopology.PronicClassification.positive_core_interval
#print axioms ArithmeticTopology.PronicClassification.real_core_iff
#print axioms ArithmeticTopology.PronicClassification.core_connected
