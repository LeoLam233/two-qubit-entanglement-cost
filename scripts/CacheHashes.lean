import Cache.Hashing
open Lean Cache.IO Cache.Hashing
def main (as : List String) : IO Unit := CacheM.run do
  let m ← getHashMemo ∅
  let needed ← m.filterByRootModules (as.map String.toName)
  for (n, h) in needed.toList do
    IO.println s!"{n} {h.asLTar}"
