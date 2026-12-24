module
public import Kielhorn421Solution
public import Lean.Util.CollectAxioms

open Lean Elab Command

run_elab do
  let name := `Kielhorn421.main_of_cited_analytic_inputs
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"SOLUTION AUDIT PASS: {name}: {axioms}"
