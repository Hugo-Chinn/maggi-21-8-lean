import Maggi.Global218
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let top := ``Maggi.Water.theorem21_8_global
  let (_, s) := ((CollectAxioms.collect top).run env).run {}
  IO.println s!"-- {top}: {s.axioms}"
  for n in s.visited do
    if (`Maggi).isPrefixOf n then
      if let some c := env.checked.get.find? n then
        let ds := c.getUsedConstantsAsSet.toList.filter (fun m => (`Maggi).isPrefixOf m)
        IO.println (String.intercalate "\t" (toString n :: ds.map toString))
