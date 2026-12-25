import ArithmeticTopology.PronicEndpointRigidity
import ArithmeticTopology.DoubleZeroOrbit

/-! Endpoint uniqueness for the original bounded integer series. These
statements do not identify an isolated double zero with an actual core point. -/
noncomputable section
namespace ArithmeticTopology.PronicEndpointSeries

/-- At q≥3 the genuine pronic double-zero expansion has exactly the
first digit2q−1 and constant tail−(q−1)². -/
theorem endpoint_digits {q : ℕ} (hq : 3≤q) {d : ℕ→ℤ}
    (hd : ∀ n, |d n|≤(q:ℤ)*((q:ℤ)-1))
    (hv : HasSum (fun n : ℕ => (d n:ℝ)*((q:ℝ)⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n : ℕ => (n+1:ℝ)*(d n:ℝ)*((q:ℝ)⁻¹)^(n+1)) 0) :
    d 0=2*(q:ℤ)-1 ∧ ∀ n, d (n+1)=-(((q:ℤ)-1)^2) := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hqn : (q:ℝ)-1≠0 := by linarith
  have hcastZ : ((q*(q-1):ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  have hcastR : ((q*(q-1):ℕ):ℝ)=(q:ℝ)*((q:ℝ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  obtain ⟨s,hs,hb,ht⟩ := DoubleZeroOrbit.exists_bounded_orbit (h:=q*(q-1))
    (by linarith : 1<(q:ℝ)) (fun n => by simpa only [hcastZ] using hd n) hv hw
  have hp : ((q*(q-1):ℕ):ℝ)/((q:ℝ)-1)=(q:ℝ) := by rw [hcastR]; field_simp
  have hV : ((q*(q-1):ℕ):ℝ)/((q:ℝ)-1)^2=(q:ℝ)/((q:ℝ)-1) := by
    rw [hcastR]
    field_simp
    ring
  apply PronicEndpointRigidity.endpoint_orbit_digits (q:=(q:ℤ)) (by exact_mod_cast hq) s d hs
  · intro n
    simpa only [Int.cast_natCast,hp,hV] using hb n
  · intro n
    exact (abs_le.mp (hd n)).1
  · simpa only [Int.cast_natCast] using ht

/-- The exceptional height-two endpoint has the uniquely forced digits
2,2,−2,−2,...; this is a series statement, not core membership. -/
theorem height_two_endpoint_digits {d : ℕ→ℤ}
    (hd : ∀ n, |d n|≤2)
    (hv : HasSum (fun n : ℕ => (d n:ℝ)*((2:ℝ)⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n : ℕ => (n+1:ℝ)*(d n:ℝ)*((2:ℝ)⁻¹)^(n+1)) 0) :
    d 0=2 ∧ d 1=2 ∧ ∀ n, d (n+2)=-2 := by
  obtain ⟨s,hs,hb,ht⟩ := DoubleZeroOrbit.exists_bounded_orbit (h:=2)
    (by norm_num : (1:ℝ)<2) hd hv hw
  apply PronicEndpointRigidity.height_two_orbit_digits s d hs _ hd ht
  intro n
  convert hb n using 1 <;> norm_num

end ArithmeticTopology.PronicEndpointSeries
#print axioms ArithmeticTopology.PronicEndpointSeries.endpoint_digits
#print axioms ArithmeticTopology.PronicEndpointSeries.height_two_endpoint_digits
