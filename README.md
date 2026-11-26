# Connectedness at pronic heights: Lean 4 statements and verification reports

Bernat Espigulé · Universitat de Girona

Statement files and verification reports of the Lean 4 formalization of Theorem A of

> B. Espigulé, *The closure of the nonreal roots of bounded-height polynomials is
> connected exactly at pronic heights*, [arXiv:2611.14517](https://arxiv.org/abs/2611.14517).

For an integer h ≥ 1, let ℛ_h be the set of complex roots of the nonzero integer
polynomials whose coefficients have absolute value at most h, let 𝒵_h be its
closure, and let 𝒞_h be the closure of its nonreal points. Theorem A says that
𝒞_h is connected if and only if h = q(q − 1) for an integer q ≥ 2.

## The statement in Lean

From `formal/Review/ShortVersion.lean` (definitions at lines 69–81, statement at
lines 195–200):

```lean
def HeightAtMost (h : ℕ) (p : ℤ[X]) : Prop := ∀ k : ℕ, |p.coeff k| ≤ (h : ℤ)

def R (h : ℕ) : Set ℂ :=
  {z | ∃ p : ℤ[X], p ≠ 0 ∧ HeightAtMost h p ∧ p.eval₂ (Int.castRingHom ℂ) z = 0}

def Z (h : ℕ) : Set ℂ := closure (R h)

def C (h : ℕ) : Set ℂ := closure {z | z ∈ R h ∧ z.im ≠ 0}

theorem main_theorem (h : ℕ) (hh : 1 ≤ h) :
    (IsConnected (C h) ↔ ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)) ∧
    ((¬ ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)) →
      ∃ p : Fin 5 → ℂ, (∀ i, p i ∈ C h) ∧
        Function.Injective fun i => connectedComponentIn (C h) (p i)) ∧
    IsConnected (Z h \ {0}) ∧ LocallyConnectedSpace (Z h \ {0} : Set ℂ)
```

The definitions use Mathlib only. The lemmas `R_eq`, `Z_eq` and `C_eq` in the same
file show by `rfl` that they are the definitions used throughout the development.

## Theorem A, clause by clause

| Theorem A of arXiv:2611.14517 | Lean statement |
|---|---|
| 𝒞_h is connected if and only if h = q(q − 1), q ≥ 2 | `ShortVersion.main_theorem`, first clause; also `Review.main_theorem` |
| 𝒞_h is locally connected at those heights | `ShortVersion.connected_heights_retract` |
| at every other height 𝒞_h has at least five connected components | `ShortVersion.main_theorem`, second clause |
| 𝒵_h ∖ {0} is connected and locally connected at every height | `ShortVersion.main_theorem`, third and fourth clauses |

## Contents

| path | contents |
|---|---|
| `formal/Review/MainTheorem.lean` | start here: the classification, the root–IFS dictionary and nonreal regularity, restated with self-contained definitions |
| `formal/Review/ShortVersion.lean` | the headline statements (classification, counting, connected heights, thresholds, integer heights, double zeros) restated with self-contained definitions |
| `formal/lean-toolchain`, `formal/lakefile.lean`, `formal/lake-manifest.json` | the pins: Lean 4.19.0 and Mathlib commit `c44e0c8` |
| `reports/` | results of the checks on the reference machine, 21–22 October 2026 |

**The full development.** The two statement files import the `ArithmeticTopology`
library (1,193 modules, about 297,000 lines), so building them requires the full
archive, which also holds the scripts that produced the reports and the Python
certificate suites. The archive is available from the author on request.

## How the development was checked

| check | result | report |
|---|---|---|
| escape-hatch scan | 1,196 Lean files; no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial def`, `opaque`, `#eval` or custom syntax | `reports/source_scan.txt` |
| build with warnings as errors | `lake build --wfail`: 0 errors, 0 warnings | `reports/build.md` |
| axiom audit of the whole development | 81,262 declarations (55,324 theorems), dependency closure of 126,145 constants: only `propext`, `Classical.choice`, `Quot.sound` | `reports/axiom_union.txt` |
| the same audit including the statement files | 81,324 declarations: the same three axioms | `reports/axiom_union_short.txt` |
| independent kernel replay | lean4checker v4.19.0: every module passed, after a negative control (a deliberately unsound module) was rejected | `reports/lean4checker.md` |
| second platform | the 1,191 frozen modules were first built on Linux (x86-64) on 1 October 2026; the reports here are from macOS (arm64) | `reports/build.md` |
| independent Python certificate suites | 5 of 5 passed | `reports/python_checks.md` |

## Scope

- **Claim.** Theorem A of arXiv:2611.14517, all four clauses, as listed in the
  table above. Theorems B, C and D of the paper are outside the scope of this
  repository.
- **Versions.** The formalization was built in September and October 2026 against
  an earlier version of the manuscript, then titled *Arithmetic topology of roots
  of bounded-height integer polynomials*. "Short version", "expanded version",
  candidate tags and commit hashes in these files refer to that manuscript and its
  archive. The arXiv paper was posted before this repository was public and does
  not refer to it yet.
- **What Lean checks.** Lean verifies the formal statements, not the printed
  arguments, and several formal proofs take a different route from the printed
  ones. Whether a formal statement says what the paper says is settled by reading
  it. That is why the headline statements are restated here with self-contained
  definitions: they can be compared with the paper without opening the library.
- **Coverage.** The archive's statement map has one entry for each of the 98
  numbered statements of that manuscript version. It binds 85 of them to Lean
  theorems (the map's categories: restated 7, identical 14, equivalent 64) and
  records 13 as proved in print or only partly in Lean. One part of one
  certificate record is checked by the Python certificate suites, not in Lean. A
  script validates the map: 98 entries for 98 statements, fields consistent, no
  text drift, and all 398 cited Lean names exported with the three standard axioms
  (`reports/build.md`).

## Use of AI systems

The Lean development was written with the assistance of AI systems (OpenAI ChatGPT
and Codex) at the author's direction, and Anthropic Claude assisted with assembling
and checking the verification archive. The kernel checks, the axiom audit and the
kernel replay reported here are deterministic and do not depend on those systems.

## License and citation

Apache-2.0; see `LICENSE`. Citation metadata: `CITATION.cff`.
