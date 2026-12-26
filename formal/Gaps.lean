import Gaps.Results

/-!
# Theorem E and its corollaries

This library proves Theorem E, on the real double zeros at the heights `1`, `3`, `4` and `7`, and Corollaries 1.2
and 1.3; see `Gaps/Results.lean`. The proof follows Section 8 of the paper, with a simpler analysis at a tip: of the
digits after a tip it only uses that all their remainders are at most `1 + δ` for a very small `δ`
(`Data.tail_of_min`), and not that they are greedy expansions with exceptions.

| files | content |
|---|---|
| `Tails`, `Greedy` | digit sequences, their weights and moments; greedy expansions |
| `Local`, `Exist`, `Frame`, `Realize` | double zeros next to a given one: comparison and existence |
| `Tip`, `Move` | tips; a usable pattern gives a gap and a new tip |
| `Iterate`, `Accumulate` | infinitely many gaps; the point at which they accumulate |
| `Check`, `Valid` | fixed-point arithmetic with natural numbers |
| `SepCheck`, `SepSound`, `LandCheck`, `LandSound` | the finite checks at a pattern, and their soundness |
| `Start`, `StartTip`, `FirstTip`, `KCheck`, `Run` | the first tip |
| `Build`, `Split` | infinitely many components, from the data of a height |
| `Below`, `LeastZero` | the first tip is the least double zero of all; the position of the gaps |
| `Height1Data`, `Height1Sep`, `Height1Land`, `Height1`, `Height3`, `Height4`, `Height7` | the data of the four heights; Lean's kernel evaluates the finite checks |
| `Results` | the theorems |
-/
