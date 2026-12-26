import Pronic
import Gaps

/-!
Axiom audit. `#audit` goes through every declaration of the modules `Pronic.*`, `Gaps.*` and
`ArithmeticTopology.*`, collects the axioms on which it depends, and fails if one of them is not
`propext`, `Classical.choice` or `Quot.sound`. The main results are listed afterwards.
-/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names : Array (Name × Bool) := env.constants.fold (init := #[]) fun acc name info =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let mod := env.header.moduleNames[idx.toNat]!
      if [`Pronic, `Gaps, `ArithmeticTopology].any (·.isPrefixOf mod) then
        acc.push (name, match info with | ConstantInfo.thmInfo _ => true | _ => false)
      else acc
    | none => acc
  let theorems := (names.filter (·.2)).size
  let mut bad : Array Name := #[]
  for (name, _) in names do
    let axs ← liftCoreM (collectAxioms name)
    unless axs.all (allowed.contains ·) do bad := bad.push name
  if bad.isEmpty then
    logInfo m!"audit: {names.size} declarations ({theorems} theorems) in the modules Pronic.*, Gaps.* and ArithmeticTopology.*; no axioms other than {allowed}"
  else
    throwError "unexpected axioms in: {bad}"

#audit

-- the numbered statements of Sections 2 to 7, without hypotheses
#print axioms Pronic.proposition_2_1
#print axioms Pronic.lemma_2_2
#print axioms Pronic.proposition_2_3
#print axioms Pronic.proposition_2_4
#print axioms Pronic.proposition_2_5
#print axioms Pronic.lemma_2_6
#print axioms Pronic.lemma_2_7
#print axioms Pronic.pronic_double_zero_bound
#print axioms Pronic.proposition_4_4
#print axioms Pronic.corollary_4_5_live
#print axioms Pronic.theorem_4_6
#print axioms Pronic.corollary_4_7
#print axioms Pronic.exists_live_square_adjacent
#print axioms Pronic.proposition_7_2
-- the main results, without hypotheses
#print axioms Pronic.real_slice
#print axioms Pronic.core_annulus
#print axioms Pronic.nonzero_root_closure
#print axioms Pronic.isPronic_of_isConnected
#print axioms Pronic.nonpronic_components
#print axioms Pronic.theorem_B_interior
#print axioms Pronic.theorem_C
#print axioms Pronic.theorem_D_i
#print axioms Pronic.theorem_D_i_active
#print axioms Pronic.A_subset_D
#print axioms Pronic.interval_subset_A
#print axioms Pronic.pronic_lower_bound
#print axioms Pronic.one_line
#print axioms Pronic.Gaps.theorem_E
#print axioms Pronic.Gaps.theorem_D_all
#print axioms Pronic.Gaps.corollary_1_3
-- from the statement `Pronic.PronicContinuation`
#print axioms Pronic.D_pronic
#print axioms Pronic.pronic_core
#print axioms Pronic.theorem_A_large
#print axioms Pronic.theorem_B_of
#print axioms Pronic.corollary_1_1_of
#print axioms Pronic.realPoints_of
#print axioms Pronic.Gaps.corollary_1_2_of
-- the separation of components
#print axioms Pronic.Cascade.Radius.separation
#print axioms Pronic.Cascade.Ref.smallParts
#print axioms Pronic.Cascade.Ref.unique
#print axioms Pronic.Cascade.Ref.exists_double
#print axioms Pronic.Cascade.Flexible.mem_A
#print axioms Pronic.Live.exists_live_witness
#print axioms Pronic.Cascade.table9
#print axioms Pronic.Cascade.table25
