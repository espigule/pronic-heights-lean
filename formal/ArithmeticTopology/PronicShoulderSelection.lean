import ArithmeticTopology.PronicBandSelection
import ArithmeticTopology.PronicPhaseMonotonicity

/-! The least-crossing index three lies in the exact rational shoulder. -/
noncomputable section
namespace ArithmeticTopology.PronicShoulderSelection

def endpoint (q : ℝ) := q-(1/2+3/(4*q^4))/q^3

private theorem inverse_cube_le {q : ℝ} (hq : 4≤q) : 1/q^3≤1/q := by
  have hq0 : 0<q := by linarith
  apply one_div_le_one_div_of_le hq0
  nlinarith [sq_nonneg (q-1)]

private theorem endpoint_bounds {q : ℝ} (hq : 4≤q) :
    endpoint q∈Set.Icc (q-1/q) q := by
  have hq0 : 0<q := by linarith
  have hq4 : (4:ℝ)^4≤q^4 := by gcongr
  have hdiv : 0≤3/(4*q^4) := by positivity
  have hdiv' : 3/(4*q^4)≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<4*q^4)).mpr
    nlinarith
  have hh : (1/2+3/(4*q^4))/q^3≤1/q^3 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hn : 0≤(1/2+3/(4*q^4))/q^3 := by positivity
  dsimp [endpoint]
  exact ⟨by linarith [inverse_cube_le hq],by linarith⟩

/-- The rational shoulder endpoint is strictly beyond the cubic band centre. -/
theorem endpoint_phase {q : ℝ} (hq : 4≤q) :
    (q-endpoint q)*(endpoint q)^3<1/2 := by
  have hq0 : 0<q := by linarith
  have hq4 : (4:ℝ)^4≤q^4 := by gcongr
  have hq8 : (4:ℝ)^8≤q^8 := by gcongr
  have hinner : 0<q^4*(480*q^8-552)-108 := by
    have hh := mul_nonneg (show 0≤q^4-1 by norm_num at hq4; linarith)
      (show 0≤480*q^8-552 by norm_num at hq8; linarith)
    norm_num at hq8
    nlinarith
  have hp : 0<q^8*(q^4*(480*q^8-552)-108)+16*q^16+216*q^4+81 := by positivity
  have hid : 1/2-(q-endpoint q)*(endpoint q)^3 =
      (q^8*(q^4*(480*q^8-552)-108)+16*q^16+216*q^4+81)/(256*q^28) := by
    dsimp [endpoint]
    field_simp
    ring
  have hn : 0<1/2-(q-endpoint q)*(endpoint q)^3 := by rw [hid]; positivity
  linarith

/-- Every selected index-three point belongs to the rational shoulder used
by the actual finite and symbolic word certificates. -/
theorem initial_band {q x : ℝ} (hq : 4≤q) (hl : q-1/q^3≤x) (hr : x≤q)
    (hphase : 1/2≤(q-x)*x^3) : x≤endpoint q := by
  have hx : x∈Set.Icc (q-1/q) q := ⟨by linarith [inverse_cube_le hq],hr⟩
  have hanti := PronicPhaseMonotonicity.strictAntiOn_phase (q:=q) (m:=4)
    (by linarith) (by omega) (by norm_num; nlinarith)
  by_contra hn
  have hh := hanti.antitoneOn (endpoint_bounds hq) hx (le_of_lt (lt_of_not_ge hn))
  norm_num at hh
  linarith [endpoint_phase hq]

end ArithmeticTopology.PronicShoulderSelection
#print axioms ArithmeticTopology.PronicShoulderSelection.endpoint_phase
#print axioms ArithmeticTopology.PronicShoulderSelection.initial_band
