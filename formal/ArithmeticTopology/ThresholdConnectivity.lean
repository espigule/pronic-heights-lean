import ArithmeticTopology.MainClassification

/-! The arithmetic activation plateau remains disconnected until its final
pronic height. Both assertions concern the actual whole-plane core. -/
noncomputable section
namespace ArithmeticTopology.ThresholdConnectivity

theorem not_pronic_upper_block {q h:ℕ} (hl:q^2+1≤h) (hu:h<q*(q+1)) :
    ¬ ∃p:ℕ,2≤p ∧ h=p*(p-1) := by
  rintro ⟨p,hp,rfl⟩
  by_cases hle:p≤q
  · have hm:p*(p-1)≤q*q:=Nat.mul_le_mul hle (by omega)
    nlinarith
  · have hm:q*(q+1)≤(p-1)*p:=Nat.mul_le_mul (by omega) (by omega)
    nlinarith

theorem disconnected_upper_block {q h:ℕ} (hl:q^2+1≤h) (hu:h<q*(q+1)) :
    ¬IsConnected (coreClosure (h:ℤ)) := by
  intro hc
  exact not_pronic_upper_block hl hu ((Classification.main_classification h (by omega)).mp hc)

theorem connected_upper_endpoint {q:ℕ} (hq:1≤q) :
    IsConnected (coreClosure ((q*(q+1):ℕ):ℤ)) := by
  apply (Classification.main_classification (q*(q+1)) (by nlinarith)).mpr
  exact ⟨q+1,by omega,by simp [Nat.mul_comm]⟩

end ArithmeticTopology.ThresholdConnectivity
#print axioms ArithmeticTopology.ThresholdConnectivity.not_pronic_upper_block
#print axioms ArithmeticTopology.ThresholdConnectivity.disconnected_upper_block
#print axioms ArithmeticTopology.ThresholdConnectivity.connected_upper_endpoint
