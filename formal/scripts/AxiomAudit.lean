import Pronic
import Review.PronicHeights

/-!
Axiom audit of the main theorems and of everything behind them. `#audit` starts from every
declaration of the project modules that this file imports (`ArithmeticTopology.*`, `Pronic.*` and
`Review.*`), goes through all constants on which they depend, in Mathlib and in Lean's core library
as well, and fails if it meets an axiom other than `propext`, `Classical.choice` and `Quot.sound`,
or an unsafe or partial constant. The unsafe constants that Lean's code generator adds to a module
are not starting points; the audit shows that no declaration depends on them.

Run in `formal/`, after `lake build Pronic PronicHeights`:

    lake env lean scripts/AxiomAudit.lean
-/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ofProject (m : Name) : Bool :=
    (`ArithmeticTopology).isPrefixOf m || (`Pronic).isPrefixOf m || (`Review).isPrefixOf m
  let mut todo : Array Name := #[]
  let mut theorems := 0
  let mut generated := 0
  for (name, info) in env.constants.map₁ do
    if let some idx := env.getModuleIdxFor? name then
      if ofProject env.header.moduleNames[idx.toNat]! then
        if info.isUnsafe || info.isPartial then
          generated := generated + 1
        else
          todo := todo.push name
          if info matches .thmInfo _ then theorems := theorems + 1
  let modules := (env.header.moduleNames.filter ofProject).size
  let declarations := todo.size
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
  logInfo m!"audit passed: {modules} modules, {declarations} declarations ({theorems} theorems), \
    {seen.size} constants with everything on which they depend; axioms: {axioms.toList}; \
    left out: {generated} constants of the code generator"

#audit
