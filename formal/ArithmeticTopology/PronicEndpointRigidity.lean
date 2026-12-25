import ArithmeticTopology.CentralWords

/-! Rigidity of the actual digit sequence at a pronic double-zero endpoint. -/
noncomputable section
namespace ArithmeticTopology.PronicEndpointRigidity

private theorem saturated_next {q : ℤ} (s : ℕ→ℝ×ℝ) (d : ℕ→ℤ)
    (hp : ∀ n, |(s n).1|≤(q:ℝ))
    (hd : ∀ n, -(q*(q-1))≤d n)
    (ht : ∀ n, s (n+1)=CentralWords.step (q:ℝ) (s n) (d n))
    (n : ℕ) (hs : (s n).1=-(q:ℝ)) :
    d n=-(q*(q-1)) ∧ (s (n+1)).1=-(q:ℝ) := by
  have hb := (abs_le.mp (hp (n+1))).1
  have hdi : -((q:ℝ)*((q:ℝ)-1))≤d n := by exact_mod_cast hd n
  have he : (s (n+1)).1=(q:ℝ)*(s n).1-d n := by rw [ht]; rfl
  rw [hs] at he
  have heq : (d n:ℝ)=-((q:ℝ)*((q:ℝ)-1)) := by nlinarith
  refine ⟨by exact_mod_cast heq,?_⟩
  nlinarith

private theorem saturated_zero_impossible {q : ℤ} (hq : 3≤q)
    (s : ℕ→ℝ×ℝ) (d : ℕ→ℤ)
    (hb : ∀ n, |(s n).1|≤(q:ℝ) ∧ |(s n).2|≤(q:ℝ)/((q:ℝ)-1))
    (hd : ∀ n, -(q*(q-1))≤d n)
    (ht : ∀ n, s (n+1)=CentralWords.step (q:ℝ) (s n) (d n))
    (n : ℕ) (hs : s n=(-(q:ℝ),0)) : False := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hq0 : 0≤(q:ℝ) := by linarith
  have hr : 0<(q:ℝ)-1 := by linarith
  obtain ⟨hdi,_⟩ := saturated_next s d (fun n => (hb n).1) hd ht n (by simp [hs])
  have hv : (s (n+1)).2=-(q:ℝ) := by
    rw [ht,hs,hdi]
    dsimp [CentralWords.step]
    push_cast
    ring
  have hvb : (q:ℝ)≤(q:ℝ)/((q:ℝ)-1) := by
    simpa only [hv,abs_neg,abs_of_nonneg hq0] using (hb (n+1)).2
  have he := (le_div_iff₀ hr).mp hvb
  have hg : 0<(q:ℝ)*((q:ℝ)-2) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Every bounded actual endpoint orbit at q≥3 has the unique first digit
2q−1 followed by the constant tail −(q−1)². -/
theorem endpoint_orbit_digits {q : ℤ} (hq : 3≤q)
    (s : ℕ→ℝ×ℝ) (d : ℕ→ℤ) (hs : s 0=(1,1))
    (hb : ∀ n, |(s n).1|≤(q:ℝ) ∧ |(s n).2|≤(q:ℝ)/((q:ℝ)-1))
    (hd : ∀ n, -(q*(q-1))≤d n)
    (ht : ∀ n, s (n+1)=CentralWords.step (q:ℝ) (s n) (d n)) :
    d 0=2*q-1 ∧ ∀ n, d (n+1)=-((q-1)^2) := by
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hr : 0<(q:ℝ)-1 := by linarith
  have hV : (q:ℝ)/((q:ℝ)-1)<2 := by apply (div_lt_iff₀ hr).mpr; linarith
  have he : s 1=((q:ℝ)-d 0,2*(q:ℝ)-d 0) := by
    simpa [hs,CentralWords.step,two_mul] using ht 0
  have hdl : 2*q-1≤d 0 := by
    have hbV := (abs_le.mp (hb 1).2).2
    rw [he] at hbV
    dsimp at hbV
    have hreal : 2*(q:ℝ)-2<(d 0:ℝ) := by linarith
    have hint : 2*q-2<d 0 := by exact_mod_cast hreal
    omega
  have hdu : d 0≤2*q := by
    have hbP := (abs_le.mp (hb 1).1).1
    rw [he] at hbP
    dsimp at hbP
    have hreal : (d 0:ℝ)≤2*(q:ℝ) := by linarith
    exact_mod_cast hreal
  have hd0 : d 0=2*q-1 := by
    by_contra hn
    have hdi : d 0=2*q := by omega
    apply saturated_zero_impossible hq s d hb hd ht 1
    rw [he,hdi]
    push_cast
    congr 1 <;> ring
  have hfirst : s 1=(-((q:ℝ)-1),1) := by
    rw [he,hd0]
    push_cast
    congr 1 <;> ring
  have hfixed n (hn : s n=(-((q:ℝ)-1),1)) :
      s (n+1)=(-((q:ℝ)-1),1) ∧ d n=-((q-1)^2) := by
    let j : ℤ := d n+(q-1)^2
    have hnext : s (n+1)=(-((q:ℝ)-1)-(j:ℝ),1-(j:ℝ)) := by
      rw [ht,hn]
      apply Prod.ext <;> dsimp [CentralWords.step,j] <;> push_cast <;> ring
    have hju : j≤1 := by
      have hp := (abs_le.mp (hb (n+1)).1).1
      rw [hnext] at hp
      dsimp at hp
      have heq : (j:ℝ)≤1 := by linarith
      exact_mod_cast heq
    have hjl : 0≤j := by
      by_contra hh
      have hj : j≤-1 := by omega
      have hjR : (j:ℝ)≤-1 := by exact_mod_cast hj
      have hv := (abs_le.mp (hb (n+1)).2).2
      rw [hnext] at hv
      dsimp at hv
      linarith
    have hj0 : j=0 := by
      by_contra hh
      have hj : j=1 := by omega
      apply saturated_zero_impossible hq s d hb hd ht (n+1)
      rw [hnext,hj]
      norm_num
    constructor
    · simpa only [hj0,Int.cast_zero,sub_zero] using hnext
    · dsimp [j] at hj0
      omega
  have hstates : ∀ n, s (n+1)=(-((q:ℝ)-1),1) := by
    intro n
    induction n with
    | zero => exact hfirst
    | succ n ih => exact (hfixed (n+1) ih).1
  exact ⟨hd0,fun n => (hfixed (n+1) (hstates n)).2⟩

/-- At height two the endpoint orbit has a different, uniquely forced
prefix: two digits2 followed by the saturated tail−2. -/
theorem height_two_orbit_digits (s : ℕ→ℝ×ℝ) (d : ℕ→ℤ) (hs : s 0=(1,1))
    (hb : ∀ n, |(s n).1|≤2 ∧ |(s n).2|≤2)
    (hd : ∀ n, |d n|≤2)
    (ht : ∀ n, s (n+1)=CentralWords.step 2 (s n) (d n)) :
    d 0=2 ∧ d 1=2 ∧ ∀ n, d (n+2)=-2 := by
  have he : s 1=(2-(d 0:ℝ),4-(d 0:ℝ)) := by
    convert ht 0 using 1
    norm_num [hs,CentralWords.step]
  have hd0 : d 0=2 := by
    have hv := (abs_le.mp (hb 1).2).2
    rw [he] at hv
    dsimp at hv
    have hupper : (d 0:ℝ)≤2 := by exact_mod_cast (abs_le.mp (hd 0)).2
    have heq : (d 0:ℝ)=2 := by linarith
    exact_mod_cast heq
  have hs1 : s 1=(0,2) := by norm_num [he,hd0]
  have he2 : s 2=(-(d 1:ℝ),4-(d 1:ℝ)) := by
    convert ht 1 using 1
    norm_num [hs1,CentralWords.step]
  have hd1 : d 1=2 := by
    have hv := (abs_le.mp (hb 2).2).2
    rw [he2] at hv
    dsimp at hv
    have hupper : (d 1:ℝ)≤2 := by exact_mod_cast (abs_le.mp (hd 1)).2
    have heq : (d 1:ℝ)=2 := by linarith
    exact_mod_cast heq
  have hs2 : (s 2).1=-2 := by simp [he2,hd1]
  have hsat n (hn : (s n).1=-2) : d n=-2 ∧ (s (n+1)).1=-2 := by
    simpa using saturated_next (q:=2) s d (fun n => (hb n).1)
      (fun n => by simpa using (abs_le.mp (hd n)).1) ht n hn
  have hstates : ∀ n, (s (n+2)).1=-2 := by
    intro n
    induction n with
    | zero => exact hs2
    | succ n ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (hsat (n+2) ih).2
  exact ⟨hd0,hd1,fun n => (hsat (n+2) (hstates n)).1⟩

end ArithmeticTopology.PronicEndpointRigidity
#print axioms ArithmeticTopology.PronicEndpointRigidity.endpoint_orbit_digits
#print axioms ArithmeticTopology.PronicEndpointRigidity.height_two_orbit_digits
