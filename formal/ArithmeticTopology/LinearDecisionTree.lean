import ArithmeticTopology.LinearHalfplaneCertificate

/-! A proof-producing finite decision tree needs no trusted path interpreter.
The four children receive exactly the successful preceding tests and the
strict negation of the first failed test. The all-success branch receives all
four weak inequalities, including their boundary points. -/
namespace ArithmeticTopology.LinearHalfplaneCertificate
noncomputable section

theorem four_tests {a b c d:Halfplane} {x P V:ℝ} {Q:Prop}
    (success:Holds a x P V→Holds b x P V→Holds c x P V→Holds d x P V→Q)
    (fail0:Strict (negate a) x P V→Q)
    (fail1:Holds a x P V→Strict (negate b) x P V→Q)
    (fail2:Holds a x P V→Holds b x P V→Strict (negate c) x P V→Q)
    (fail3:Holds a x P V→Holds b x P V→Holds c x P V→Strict (negate d) x P V→Q) : Q := by
  classical
  by_cases ha:Holds a x P V
  · by_cases hb:Holds b x P V
    · by_cases hc:Holds c x P V
      · by_cases hd:Holds d x P V
        · exact success ha hb hc hd
        · exact fail3 ha hb hc (not_holds hd)
      · exact fail2 ha hb (not_holds hc)
    · exact fail1 ha (not_holds hb)
  · exact fail0 (not_holds ha)

end
end ArithmeticTopology.LinearHalfplaneCertificate
#print axioms ArithmeticTopology.LinearHalfplaneCertificate.four_tests
