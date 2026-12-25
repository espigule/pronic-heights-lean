import ArithmeticTopology.HeightTwoPhaseApproximation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace ArithmeticTopology.HeightTwoSuffixBounds
open CentralWords HeightTwoPhaseDynamics HeightTwoPhaseApproximation

def sv (p : ℝ×ℝ) : ℝ×ℝ := (p.1+p.2,p.2)
def pv (s : ℝ×ℝ) : ℝ×ℝ := (s.1-s.2,s.2)
def runSV (x : ℝ) (s : ℝ×ℝ) (ds : List ℤ) : ℝ×ℝ := sv (run x (pv s) ds)

theorem run_difference (x : ℝ) (s t : ℝ×ℝ) (ds : List ℤ) :
    (run x s ds).1-(run x t ds).1=x^ds.length*(s.1-t.1) ∧
    (run x s ds).2-(run x t ds).2=x^ds.length*(s.2-t.2+(ds.length:ℝ)*(s.1-t.1)) := by
  induction ds generalizing s t with
  | nil => simp [run]
  | cons d ds ih =>
    obtain ⟨hp,hv⟩ := ih (step x s d) (step x t d)
    simp only [run,List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    dsimp [step] at hp hv ⊢
    constructor <;> nlinarith

theorem runSV_difference (x : ℝ) (s t : ℝ×ℝ) (ds : List ℤ) :
    (runSV x s ds).1-(runSV x t ds).1=
      x^ds.length*((1+(ds.length:ℝ))*(s.1-t.1)-(ds.length:ℝ)*(s.2-t.2)) ∧
    (runSV x s ds).2-(runSV x t ds).2=
      x^ds.length*((ds.length:ℝ)*(s.1-t.1)+(1-(ds.length:ℝ))*(s.2-t.2)) := by
  obtain ⟨hp,hv⟩ := run_difference x (pv s) (pv t) ds
  dsimp [runSV,sv,pv] at *
  constructor <;> nlinarith

theorem short_state_bound {x E : ℝ} {s t : ℝ×ℝ} {ds : List ℤ}
    (hx0 : 0≤x) (hx1 : x≤46/25) (hE : 0≤E) (hlen : ds.length≤6)
    (hs : |s.1-t.1|≤E) (hv : |s.2-t.2|≤E) :
    |(runSV x s ds).1-(runSV x t ds).1|≤505*E ∧
    |(runSV x s ds).2-(runSV x t ds).2|≤505*E := by
  have hn : (ds.length:ℝ)≤6 := by exact_mod_cast hlen
  have hn0 : 0≤(ds.length:ℝ) := Nat.cast_nonneg _
  have hp0 : 0≤x^ds.length := pow_nonneg hx0 _
  have hp1 : x^ds.length≤(46/25:ℝ)^6 :=
    (pow_le_pow_left₀ hx0 hx1 _).trans (pow_le_pow_right₀ (by norm_num) hlen)
  obtain ⟨hS,hV⟩ := runSV_difference x s t ds
  rw [hS,hV,abs_mul,abs_mul,abs_of_nonneg hp0]
  have hsides := abs_le.mp hs
  have hvsides := abs_le.mp hv
  have hcS : |(1+(ds.length:ℝ))*(s.1-t.1)-(ds.length:ℝ)*(s.2-t.2)|≤13*E := by
    have ha := abs_sub ((1+(ds.length:ℝ))*(s.1-t.1)) ((ds.length:ℝ)*(s.2-t.2))
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤1+(ds.length:ℝ)),abs_of_nonneg hn0] at ha
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤1+(ds.length:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hv hn0,mul_nonneg (show 0≤6-(ds.length:ℝ) by linarith) hE]
  have hcV : |(ds.length:ℝ)*(s.1-t.1)+(1-(ds.length:ℝ))*(s.2-t.2)|≤13*E := by
    have ha := abs_add ((ds.length:ℝ)*(s.1-t.1)) ((1-(ds.length:ℝ))*(s.2-t.2))
    rw [abs_mul,abs_mul,abs_of_nonneg hn0] at ha
    have hcoef : |1-(ds.length:ℝ)|≤7 := by rw [abs_le]; constructor <;> linarith
    have hm1 := mul_le_mul hcoef hv (abs_nonneg _) (by norm_num : (0:ℝ)≤7)
    have hm2 := mul_le_mul_of_nonneg_left hs hn0
    nlinarith [mul_nonneg (show 0≤6-(ds.length:ℝ) by linarith) hE]
  constructor
  · have hh := mul_le_mul hp1 hcS (abs_nonneg _) (by positivity : (0:ℝ)≤(46/25)^6)
    nlinarith
  · have hh := mul_le_mul hp1 hcV (abs_nonneg _) (by positivity : (0:ℝ)≤(46/25)^6)
    nlinarith

theorem short_power_difference {r x : ℝ} (hx0 : 0≤x) (hxr : x≤r) (hr1 : r≤46/25)
    {k : ℕ} (hk : k≤6) : |r^k-x^k|≤130*(r-x) := by
  have hr0 : 0≤r := le_trans hx0 hxr
  have hpow := abs_pow_sub_pow_le r x k
  rw [abs_of_nonneg hr0,abs_of_nonneg hx0,max_eq_left hxr,
    abs_of_nonneg (sub_nonneg.mpr hxr)] at hpow
  by_cases hzero : k=0
  · subst k; simp only [pow_zero,sub_self,abs_zero]; nlinarith
  have hle : k-1≤5 := by omega
  have hp : r^(k-1)≤(46/25:ℝ)^5 :=
    (pow_le_pow_left₀ hr0 hr1 _).trans (pow_le_pow_right₀ (by norm_num) hle)
  have hkr : (k:ℝ)≤6 := by exact_mod_cast hk
  have hm := mul_le_mul hkr hp (pow_nonneg hr0 _) (by norm_num : (0:ℝ)≤6)
  have he := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hxr)
  nlinarith

end ArithmeticTopology.HeightTwoSuffixBounds
