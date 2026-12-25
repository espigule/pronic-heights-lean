import ArithmeticTopology.BarrierFamilies
import ArithmeticTopology.FiniteEscapeDepths

noncomputable section
namespace ArithmeticTopology.DepthHeightMonotonicity
open BarrierFamilies
namespace Norm
open NormPrefixExclusion

theorem exit_mono_height {h H:ℕ} (hh:h≤H) {c:ℂ} {s:ℝ×ℝ}
    (he:Exit H c s) : Exit h c s := by
  have hr:(h:ℝ)≤H:=by exact_mod_cast hh
  rcases he with hV|hS
  · exact Or.inl (hr.trans_lt hV)
  · exact Or.inr ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt hS)

theorem escapes_mono_height {h H:ℕ} (hh:h≤H) {c:ℂ} {N:ℕ} {s:ℝ×ℝ}
    (he:Escapes H c N s) : Escapes h c N s := by
  induction N generalizing s with
  | zero => exact exit_mono_height hh he
  | succ N ih =>
    rcases he with he|he
    · exact Or.inl (exit_mono_height hh he)
    · right
      intro d
      have hz:(h:ℤ)≤H:=by exact_mod_cast hh
      let d':FinitePrefixExclusion.Digit H:=
        ⟨d.val,⟨by linarith [d.property.1],by linarith [d.property.2]⟩⟩
      exact ih (he d')
end Norm

theorem certified_mono_height {h H bound:ℕ} (hh:h≤H) {z:ℂ}
    (hz:CertifiedDepth H bound z) : CertifiedDepth h bound z := by
  rcases hz with ⟨c,hc,N,hN,hr,he⟩|⟨c,hc,N,hN,hr,he⟩|⟨c,hc,hr⟩
  · exact Or.inl ⟨c,hc,N,hN,hr,FiniteEscapeDepths.escapes_mono_height hh he⟩
  · exact Or.inr (Or.inl ⟨c,hc,N,hN,hr,Norm.escapes_mono_height hh he⟩)
  · right;right
    refine ⟨c,hc,lt_of_le_of_lt ?_ hr⟩
    exact add_le_add_left (Real.sqrt_le_sqrt (by exact_mod_cast hh)) 1

end ArithmeticTopology.DepthHeightMonotonicity
