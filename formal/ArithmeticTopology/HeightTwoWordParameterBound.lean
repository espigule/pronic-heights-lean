import ArithmeticTopology.HeightTwoQuantitativeEntry

set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.HeightTwoWordParameterBound
open CentralWords HeightTwoDiamond

private theorem step_bounds {r x P V : ℝ} {d : ℤ} {k : ℕ}
    (hr : 5/3≤r) (hx : 0≤x) (hxr : x≤r) (hd : |d|≤2)
    (hP : |P|≤4*r^k-3) (hV : |V|≤4*((k:ℝ)+1)*r^k-3) :
    |(step x (P,V) d).1|≤4*r^(k+1)-3 ∧
    |(step x (P,V) d).2|≤4*((k:ℝ)+2)*r^(k+1)-3 := by
  have hr0 : 0≤r := by linarith
  have hp0 : 0≤4*r^k-3 := (abs_nonneg _).trans hP
  have hv0 : 0≤4*((k:ℝ)+1)*r^k-3 := (abs_nonneg _).trans hV
  have hdR : |(d:ℝ)|≤2 := by exact_mod_cast hd
  have hPv : |x*P-(d:ℝ)|≤r*(4*r^k-3)+2 := by
    calc
      _ ≤ |x*P|+|(d:ℝ)| := abs_sub _ _
      _ = x*|P|+|(d:ℝ)| := by rw [abs_mul,abs_of_nonneg hx]
      _ ≤ r*(4*r^k-3)+2 := by gcongr
  have hVv : |x*(P+V)-(d:ℝ)|≤r*((4*r^k-3)+(4*((k:ℝ)+1)*r^k-3))+2 := by
    calc
      _ ≤ |x*(P+V)|+|(d:ℝ)| := abs_sub _ _
      _ = x*|P+V|+|(d:ℝ)| := by rw [abs_mul,abs_of_nonneg hx]
      _ ≤ x*(|P|+|V|)+|(d:ℝ)| := by gcongr; exact abs_add _ _
      _ ≤ r*((4*r^k-3)+(4*((k:ℝ)+1)*r^k-3))+2 := by gcongr
  dsimp only [step]
  rw [pow_succ]
  constructor
  · nlinarith only [hPv,hr]
  · have he : x*V+x*P-(d:ℝ)=x*(P+V)-(d:ℝ) := by ring
    rw [he]
    nlinarith only [hVv,hr]

/-- Every bounded-height word has polynomial, rather than exponential-in-degree,
Jordan growth in the two actual trace coordinates. -/
theorem word_bounds {r x : ℝ} (hr : 5/3≤r) (hx : 0≤x) (hxr : x≤r)
    (ds : List ℤ) (hadm : HeightTwoDiamond.Admissible ds) :
    |(run x (1,1) ds).1|≤4*r^ds.length-3 ∧
    |(run x (1,1) ds).2|≤4*((ds.length:ℝ)+1)*r^ds.length-3 := by
  revert hadm
  induction ds using List.reverseRecOn with
  | nil => intro _; norm_num [run]
  | append_singleton ds d ih =>
    intro hadm
    have ha : HeightTwoDiamond.Admissible ds := fun a h=>hadm a (List.mem_append_left _ h)
    have hd : |d|≤2 := hadm d (List.mem_append_right _ (by simp))
    have he := step_bounds hr hx hxr hd (ih ha).1 (ih ha).2
    simpa [run_append,run,add_assoc,show (1:ℝ)+1=2 by norm_num] using he

private theorem product_difference {r x a b A E : ℝ}
    (hx : 0≤x) (hxr : x≤r) (ha : |a|≤A) (he : |a-b|≤E) :
    |x*a-r*b|≤r*E+(r-x)*A := by
  have hr : 0≤r := hx.trans hxr
  have hd : 0≤r-x := by linarith
  calc
    _ = |r*(a-b)-(r-x)*a| := by congr 1; ring
    _ ≤ |r*(a-b)|+|(r-x)*a| := abs_sub _ _
    _ = r*|a-b|+(r-x)*|a| := by rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hd]
    _ ≤ _ := by gcongr

/-- Uniform variation in the parameter for every actual height-two word. -/
theorem parameter_bounds {r x : ℝ} (hr : 5/3≤r) (hx : 0≤x) (hxr : x≤r)
    (ds : List ℤ) (hadm : HeightTwoDiamond.Admissible ds) :
    |(run x (1,1) ds).1-(run r (1,1) ds).1|≤4*(r-x)*(ds.length:ℝ)*r^ds.length ∧
    |(run x (1,1) ds).2-(run r (1,1) ds).2|≤8*(r-x)*(ds.length:ℝ)^2*r^ds.length := by
  have hr0 : 0≤r := by linarith
  have hd : 0≤r-x := by linarith
  revert hadm
  induction ds using List.reverseRecOn with
  | nil => intro _; norm_num [run]
  | append_singleton ds d ih =>
    intro hadm
    have ha : HeightTwoDiamond.Admissible ds := fun a h=>hadm a (List.mem_append_left _ h)
    obtain ⟨hP,hV⟩ := ih ha
    obtain ⟨hbP,hbV⟩ := word_bounds hr hx hxr ds ha
    have hbP' : |(run x (1,1) ds).1|≤4*r^ds.length := by linarith
    have hbV' : |(run x (1,1) ds).2|≤4*((ds.length:ℝ)+1)*r^ds.length := by linarith
    have hp := product_difference hx hxr hbP' hP
    have hv := product_difference hx hxr hbV' hV
    have hk : 0≤(ds.length:ℝ) := Nat.cast_nonneg _
    have hpow : 0≤r^ds.length := pow_nonneg hr0 _
    have hpfin : r*(4*(r-x)*(ds.length:ℝ)*r^ds.length)+(r-x)*(4*r^ds.length)≤
        4*(r-x)*((ds.length:ℝ)+1)*r^(ds.length+1) := by
      rw [pow_succ r ds.length]
      nlinarith only [mul_nonneg hd (mul_nonneg hpow (show 0≤r-1 by linarith))]
    have hvfin : (r*(4*(r-x)*(ds.length:ℝ)*r^ds.length)+(r-x)*(4*r^ds.length))+
        (r*(8*(r-x)*(ds.length:ℝ)^2*r^ds.length)+(r-x)*(4*((ds.length:ℝ)+1)*r^ds.length))≤
        8*(r-x)*((ds.length:ℝ)+1)^2*r^(ds.length+1) := by
      rw [pow_succ r ds.length]
      have hr1 : 0≤r-1 := by linarith
      have hr3 : 0≤3*r-1 := by linarith
      have h1 : 0≤(r-x)*r^ds.length*(r-1) := by positivity
      have h2 : 0≤(r-x)*r^ds.length*(ds.length:ℝ)*(3*r-1) := by positivity
      nlinarith only [h1,h2]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,
      Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,run_append,run]
    constructor
    · have he : (step x (run x (1,1) ds) d).1-(step r (run r (1,1) ds) d).1=
          x*(run x (1,1) ds).1-r*(run r (1,1) ds).1 := by dsimp [step]; ring
      rw [he]
      exact hp.trans hpfin
    · have he : (step x (run x (1,1) ds) d).2-(step r (run r (1,1) ds) d).2=
          (x*(run x (1,1) ds).1-r*(run r (1,1) ds).1)+
          (x*(run x (1,1) ds).2-r*(run r (1,1) ds).2) := by dsimp [step]; ring
      rw [he]
      exact (abs_add _ _).trans ((add_le_add hp hv).trans hvfin)

end ArithmeticTopology.HeightTwoWordParameterBound
#print axioms ArithmeticTopology.HeightTwoWordParameterBound.word_bounds
#print axioms ArithmeticTopology.HeightTwoWordParameterBound.parameter_bounds
