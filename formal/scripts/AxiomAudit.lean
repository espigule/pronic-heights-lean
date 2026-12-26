import Pronic
import Gaps
import Review.PronicHeights

/-!
Axiom audit of the main theorems and of everything behind them. `#audit` starts from every
declaration of the project modules that this file imports (`ArithmeticTopology.*`, `Pronic.*`, `Gaps.*`
and `Review.*`), goes through all constants on which they depend, in Mathlib and in Lean's core library
as well, and fails if it meets an axiom other than `propext`, `Classical.choice` and `Quot.sound`,
or an unsafe or partial constant. The unsafe constants that Lean's code generator adds to a module
are not starting points; the audit shows that no declaration depends on them.

Lean generates equation lemmas such as `f.eq_1` when a proof first needs them, so two modules that do
not import each other can both store the same lemma. The audit reads every stored copy, and it prints
the number of different declarations and the number of stored ones.

Run in `formal/`, after `lake build Pronic Gaps PronicHeights`:

    lake env lean scripts/AxiomAudit.lean
-/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ofProject (m : Name) : Bool :=
    [`ArithmeticTopology, `Pronic, `Gaps, `Review].any (·.isPrefixOf m)
  let mut todo : Array Name := #[]
  let mut names : NameSet := {}
  let mut theorems := 0
  let mut stored := 0
  let mut storedTheorems := 0
  let mut generated := 0
  let mut modules := 0
  for module in env.header.moduleNames, data in env.header.moduleData do
    if ofProject module then
      modules := modules + 1
      for name in data.constNames, info in data.constants do
        if info.isUnsafe || info.isPartial then
          generated := generated + 1
        else
          let isTheorem := info matches .thmInfo _
          stored := stored + 1
          if isTheorem then storedTheorems := storedTheorems + 1
          unless names.contains name do
            names := names.insert name
            if isTheorem then theorems := theorems + 1
          todo := todo.push name
          for used in info.getUsedConstantsAsSet do todo := todo.push used
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while todo.size > 0 do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "audit: unknown constant {name}"
    if info.isUnsafe || info.isPartial then throwError "audit: {name} is unsafe or partial"
    if info matches .axiomInfo _ then axioms := axioms.insert name
    for used in info.getUsedConstantsAsSet do
      unless seen.contains used do todo := todo.push used
  let bad := axioms.toList.filter (!allowed.contains ·)
  unless bad.isEmpty do throwError "audit: unexpected axioms {bad}"
  logInfo m!"audit passed: {modules} modules, {names.size} declarations ({theorems} theorems), \
    counted with every stored copy {stored} ({storedTheorems} theorems); {seen.size} constants with \
    everything on which they depend; axioms: {axioms.toList}; left out: {generated} constants of the \
    code generator"

#audit
