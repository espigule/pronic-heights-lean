import ArithmeticTopology.PronicCentralCells

noncomputable section
namespace ArithmeticTopology.LowQGuardCells
open PronicFixedCells PronicCentralCells
def inverseB (q : ℝ) (c : Cell) : Cell :=
  ⟨(2*c.v-c.s)/q,(c.v-(q-1)*(q-2))/q,c.slope/q,c.eta⟩
def inverseIter (q : ℝ) : ℕ → Cell → Cell
  | 0,c => c
  | n+1,c => inverseIter q n (inverseB q c)
def U (q : ℝ) (j : ℕ) (eta : ℝ) := inverseIter q j (baseP q eta)
def W (q : ℝ) (j : ℕ) (eta : ℝ) := traceStep q (-((q-1)*(q-2)-1)) (U q j eta)
def R (q : ℝ) (ell : ℕ) (k : ℝ) (ds : List ℝ) (eta : ℝ) : Cell :=
  let common := (q+1)/((q-1)*q^ell)+q^2*(3-2*q)/(4*(q-1)^2)
  evolve q ds ⟨-q/(q-1)+common+k,q*(q-2)/(q-1)+common-q^2/(4*(q-1))+2*k,q^2/(q-1),eta⟩
def variableW (q : ℝ) : Cell :=
  ⟨-1/(q-1),-((q-1)^2+1)/(q-1),1/((q-1)*q^3),(q-1)*q^3/220⟩
def variableU (q : ℝ) : Cell :=
  ⟨(q-2)/(q-1),-(q-2)^2/(q-1),1/((q-1)*q^3),(q-1)*q^3/220⟩
def q4c0 : Cell := variableW 4
def q4c1 : Cell := W 4 4 (5120000/282475249:ℝ)
def q4c2 : Cell := W 4 3 (5120000/282475249:ℝ)
def q4c3 : Cell := W 4 2 (512000/282475249:ℝ)
def q4c4 : Cell := W 4 1 (512000/282475249:ℝ)
def q4c5 : Cell := R 4 1 0 [] (26112/282475249:ℝ)
def q4c6 : Cell := R 4 1 0 [9] (26112/282475249:ℝ)
def q4c7 : Cell := R 4 1 0 [9, 5] (26112/282475249:ℝ)
def q4c8 : Cell := R 4 1 0 [8, 12] (26112/282475249:ℝ)
def q4c9 : Cell := R 4 1 0 [8] (26112/282475249:ℝ)
def q4c10 : Cell := R 4 0 0 [] (36480/282475249:ℝ)
def q4c11 : Cell := R 4 0 0 [9] (36480/282475249:ℝ)
def q4c12 : Cell := R 4 0 0 [9, 5] (36480/282475249:ℝ)
def q4c13 : Cell := R 4 0 0 [8] (36480/282475249:ℝ)
def q4c14 : Cell := PronicCentralCells.P 4 [-7, -7] (136704/282475249:ℝ)
def q4c15 : Cell := PronicCentralCells.P 4 [-7] (136704/282475249:ℝ)
def q4c16 : Cell := PronicCentralCells.P 4 [] (136704/282475249:ℝ)
def q4c17 : Cell := U 4 1 (512000/282475249:ℝ)
def q4c18 : Cell := U 4 2 (5120000/282475249:ℝ)
def q4c19 : Cell := U 4 3 (5120000/282475249:ℝ)
def q4c20 : Cell := variableU 4
def chain4 : List Cell := [q4c0,q4c1,q4c2,q4c3,q4c4,q4c5,q4c6,q4c7,q4c8,q4c9,q4c10,q4c11,q4c12,q4c13,q4c14,q4c15,q4c16,q4c17,q4c18,q4c19,q4c20]
def q5c0 : Cell := variableW 5
def q5c1 : Cell := W 5 4 (5120000/3486784401:ℝ)
def q5c2 : Cell := W 5 3 (5120000/3486784401:ℝ)
def q5c3 : Cell := W 5 2 (512000/3486784401:ℝ)
def q5c4 : Cell := W 5 1 (512000/3486784401:ℝ)
def q5c5 : Cell := R 5 1 0 [] (34816/5811307335:ℝ)
def q5c6 : Cell := R 5 0 0 [] (9728/1162261467:ℝ)
def q5c7 : Cell := R 5 0 0 [14] (9728/1162261467:ℝ)
def q5c8 : Cell := PronicCentralCells.P 5 [-13, -14] (45568/1162261467:ℝ)
def q5c9 : Cell := PronicCentralCells.P 5 [-13, -14, -20] (159232/1162261467:ℝ)
def q5c10 : Cell := PronicCentralCells.P 5 [-13, -15, -11] (159232/1162261467:ℝ)
def q5c11 : Cell := PronicCentralCells.P 5 [-13, -15] (45568/1162261467:ℝ)
def q5c12 : Cell := PronicCentralCells.P 5 [-13] (45568/1162261467:ℝ)
def q5c13 : Cell := PronicCentralCells.P 5 [-14] (45568/1162261467:ℝ)
def q5c14 : Cell := PronicCentralCells.P 5 [] (45568/1162261467:ℝ)
def q5c15 : Cell := U 5 1 (512000/3486784401:ℝ)
def q5c16 : Cell := U 5 2 (5120000/3486784401:ℝ)
def q5c17 : Cell := U 5 3 (5120000/3486784401:ℝ)
def q5c18 : Cell := variableU 5
def chain5 : List Cell := [q5c0,q5c1,q5c2,q5c3,q5c4,q5c5,q5c6,q5c7,q5c8,q5c9,q5c10,q5c11,q5c12,q5c13,q5c14,q5c15,q5c16,q5c17,q5c18]
def q6c0 : Cell := variableW 6
def q6c1 : Cell := W 6 4 (5120000/25937424601:ℝ)
def q6c2 : Cell := W 6 3 (5120000/25937424601:ℝ)
def q6c3 : Cell := W 6 2 (512000/25937424601:ℝ)
def q6c4 : Cell := W 6 1 (512000/25937424601:ℝ)
def q6c5 : Cell := R 6 1 0 [] (17408/25937424601:ℝ)
def q6c6 : Cell := R 6 0 0 [] (24320/25937424601:ℝ)
def q6c7 : Cell := R 6 0 0 [21] (24320/25937424601:ℝ)
def q6c8 : Cell := PronicCentralCells.P 6 [-21, -24] (136704/25937424601:ℝ)
def q6c9 : Cell := PronicCentralCells.P 6 [-21, -24, -30] (477696/25937424601:ℝ)
def q6c10 : Cell := PronicCentralCells.P 6 [-21, -25, -19] (477696/25937424601:ℝ)
def q6c11 : Cell := PronicCentralCells.P 6 [-21, -25] (136704/25937424601:ℝ)
def q6c12 : Cell := PronicCentralCells.P 6 [-21] (136704/25937424601:ℝ)
def q6c13 : Cell := PronicCentralCells.P 6 [-21, -30] (136704/25937424601:ℝ)
def q6c14 : Cell := R 6 0 1 [26] (24320/25937424601:ℝ)
def q6c15 : Cell := PronicCentralCells.P 6 [-22] (136704/25937424601:ℝ)
def q6c16 : Cell := PronicCentralCells.P 6 [] (136704/25937424601:ℝ)
def q6c17 : Cell := U 6 1 (512000/25937424601:ℝ)
def q6c18 : Cell := U 6 2 (5120000/25937424601:ℝ)
def q6c19 : Cell := U 6 3 (5120000/25937424601:ℝ)
def q6c20 : Cell := variableU 6
def chain6 : List Cell := [q6c0,q6c1,q6c2,q6c3,q6c4,q6c5,q6c6,q6c7,q6c8,q6c9,q6c10,q6c11,q6c12,q6c13,q6c14,q6c15,q6c16,q6c17,q6c18,q6c19,q6c20]
def q7c0 : Cell := variableW 7
def q7c1 : Cell := W 7 4 (5120000/137858491849:ℝ)
def q7c2 : Cell := W 7 3 (5120000/137858491849:ℝ)
def q7c3 : Cell := W 7 2 (512000/137858491849:ℝ)
def q7c4 : Cell := W 7 1 (512000/137858491849:ℝ)
def q7c5 : Cell := R 7 1 0 [] (104448/965009442943:ℝ)
def q7c6 : Cell := R 7 0 0 [] (145920/965009442943:ℝ)
def q7c7 : Cell := R 7 0 0 [30] (145920/965009442943:ℝ)
def q7c8 : Cell := R 7 0 0 [29] (145920/965009442943:ℝ)
def q7c9 : Cell := R 7 0 1 [] (145920/965009442943:ℝ)
def q7c10 : Cell := R 7 0 1 [37] (145920/965009442943:ℝ)
def q7c11 : Cell := R 7 0 1 [36] (145920/965009442943:ℝ)
def q7c12 : Cell := PronicCentralCells.P 7 [-32, -30] (136704/137858491849:ℝ)
def q7c13 : Cell := PronicCentralCells.P 7 [-32] (136704/137858491849:ℝ)
def q7c14 : Cell := PronicCentralCells.P 7 [] (136704/137858491849:ℝ)
def q7c15 : Cell := U 7 1 (512000/137858491849:ℝ)
def q7c16 : Cell := U 7 2 (5120000/137858491849:ℝ)
def q7c17 : Cell := U 7 3 (5120000/137858491849:ℝ)
def q7c18 : Cell := variableU 7
def chain7 : List Cell := [q7c0,q7c1,q7c2,q7c3,q7c4,q7c5,q7c6,q7c7,q7c8,q7c9,q7c10,q7c11,q7c12,q7c13,q7c14,q7c15,q7c16,q7c17,q7c18]
end ArithmeticTopology.LowQGuardCells
