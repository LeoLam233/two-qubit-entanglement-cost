import EC2
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  for (n,c) in env.constants do
    if (`EC2).isPrefixOf n then
      if let some idx := env.getModuleIdxFor? n then
        if c.isTheorem then
          IO.println s!"{env.header.moduleNames[idx.toNat]!}\t{n}"
