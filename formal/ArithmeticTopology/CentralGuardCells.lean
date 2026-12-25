import ArithmeticTopology.PronicCentralCells

noncomputable section
namespace ArithmeticTopology.CentralGuardCells
open PronicCentralCells
def r0c0 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q (-1 + ((1/4:ℝ) * q)) [] (etaPhi q m)
def r0c1 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q (-1 + ((1/4:ℝ) * q)) [(2 + ((-5/4:ℝ) * q) + (q * (-1 + q)))] (etaPhi q m)
def r0c2 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q (-1 + ((1/4:ℝ) * q)) [(1 + ((-5/4:ℝ) * q) + (q * (-1 + q)))] (etaPhi q m)
def r0c3 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [(-2 + (-1 * (q)^2) + ((11/4:ℝ) * q)),(-2 + (-1 * (q)^2) + ((11/4:ℝ) * q))] (etaP q m)
def r0c4 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [(-2 + (-1 * (q)^2) + ((11/4:ℝ) * q))] (etaP q m)
def r0c5 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [] (etaP q m)
def chain0 (q:ℝ) (m:ℕ) : List PronicFixedCells.Cell := [r0c0 q m,r0c1 q m,r0c2 q m,r0c3 q m,r0c4 q m,r0c5 q m]
def r1c0 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-5/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q m)
def r1c1 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-5/4:ℝ) + ((1/4:ℝ) * q)) [((3/2:ℝ) + ((-3/2:ℝ) * q) + (q * (-1 + q)))] (etaPhi q m)
def r1c2 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-7/4:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q)),((1/2:ℝ) + ((-1/2:ℝ) * q) + (-1 * (-1 + q) * (-2 + q)))] (etaP q m)
def r1c3 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-7/4:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q)),((-1/2:ℝ) + ((-1/2:ℝ) * q) + (-1 * (-1 + q) * (-2 + q)))] (etaP q m)
def r1c4 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-7/4:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q))] (etaP q m)
def r1c5 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [] (etaP q m)
def chain1 (q:ℝ) (m:ℕ) : List PronicFixedCells.Cell := [r1c0 q m,r1c1 q m,r1c2 q m,r1c3 q m,r1c4 q m,r1c5 q m]
def r2c0 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-3/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q m)
def r2c1 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-3/2:ℝ) + ((1/4:ℝ) * q)) [((3/2:ℝ) + ((-7/4:ℝ) * q) + (q * (-1 + q)))] (etaPhi q m)
def r2c2 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-3/2:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q)),((1/2:ℝ) + ((-3/4:ℝ) * q) + (-1 * (-1 + q) * (-2 + q)))] (etaP q m)
def r2c3 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-3/2:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q)),((-1/2:ℝ) + ((-3/4:ℝ) * q) + (-1 * (-1 + q) * (-2 + q)))] (etaP q m)
def r2c4 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-3/2:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q))] (etaP q m)
def r2c5 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-5/2:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q))] (etaP q m)
def r2c6 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [] (etaP q m)
def chain2 (q:ℝ) (m:ℕ) : List PronicFixedCells.Cell := [r2c0 q m,r2c1 q m,r2c2 q m,r2c3 q m,r2c4 q m,r2c5 q m,r2c6 q m]
def r3c0 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-7/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q m)
def r3c1 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-7/4:ℝ) + ((1/4:ℝ) * q)) [((-1 + q) * (-2 + q))] (etaPhi q m)
def r3c2 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-7/4:ℝ) + ((1/4:ℝ) * q)) [(-1 + ((-1 + q) * (-2 + q)))] (etaPhi q m)
def r3c3 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-3/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q m)
def r3c4 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-3/4:ℝ) + ((1/4:ℝ) * q)) [(2 + (q * (-2 + q)))] (etaPhi q m)
def r3c5 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := Phi q ((-3/4:ℝ) + ((1/4:ℝ) * q)) [(1 + (q * (-2 + q)))] (etaPhi q m)
def r3c6 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-9/4:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q)),(-1 * (-1 + q) * (-2 + q))] (etaP q m)
def r3c7 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [((-9/4:ℝ) + (-1 * (q)^2) + ((11/4:ℝ) * q))] (etaP q m)
def r3c8 (q:ℝ) (m:ℕ) : PronicFixedCells.Cell := P q [] (etaP q m)
def chain3 (q:ℝ) (m:ℕ) : List PronicFixedCells.Cell := [r3c0 q m,r3c1 q m,r3c2 q m,r3c3 q m,r3c4 q m,r3c5 q m,r3c6 q m,r3c7 q m,r3c8 q m]
end ArithmeticTopology.CentralGuardCells
