import EC2

/-!
A read-only observer of declarations by origin module. No prefix test on the
declaration name: private, equation, structure-projection and generated
theorems are included. Nothing in EC2 imports this script.
-/
open Lean
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.universes true
set_option pp.explicit true
set_option pp.notation false
set_option format.width 160
set_option pp.maxSteps 10000000
#eval show MetaM Unit from do
  let env := (← getEnv).setExporting false
  let mut found : Array (Name × Name) := #[]
  for (n, c) in env.constants do
    if c.isTheorem then
      if let some idx := env.getModuleIdxFor? n then
        let mod := env.header.moduleNames[idx.toNat]!
        if (Name.mkSimple "EC2").isPrefixOf mod then
          found := found.push (n,mod)
  for (n,mod) in found.qsort (fun a b => a.1.toString < b.1.toString) do
    let some c := env.find? n | throwError "Unknown declaration {n}"
    let axioms ← collectAxioms n
    IO.println s!"declaration\t{mod}\t{n}"
    IO.println (← Meta.ppExpr c.type).pretty
    IO.println s!"axioms\t{n}\t{String.intercalate "," (axioms.toList.map Name.toString)}"
  IO.println s!"theorem-total\t{found.size}"
