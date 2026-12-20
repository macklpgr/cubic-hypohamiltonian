import Lean.Replay
import Lean.Util.CollectAxioms

/- Load the dependencies first. Local declarations are data, not imports.
   Replay each one through Lean's kernel in a separate environment. -/
open Lean

def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := mods.map String.toName
  let mut imports : Array Import := #[]
  let mut batches : Array (Std.HashMap Name ConstantInfo) := #[]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  for mod in names do
    let (info, _) ← readModuleData (← findOLean mod)
    for imp in info.imports do
      unless names.contains imp.module || imports.any (fun v => v.module == imp.module) do
        unless imp.module == `Init || imp.module == `Std || (`Mathlib).isPrefixOf imp.module do
          throw <| IO.userError s!"Unexpected dependency {imp.module}"
        imports := imports.push imp
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for c in info.constants do
      if let .axiomInfo _ := c then throw <| IO.userError s!"Local axiom {c.name}"
      -- Lean may generate the same auxiliary congruence theorem in
      -- several modules. Replay one copy after checking that the types agree.
      if let some earlier := seen[c.name]? then
        unless earlier.type == c.type && earlier.levelParams == c.levelParams do
          throw <| IO.userError s!"Inconsistent local constant: {c.name}"
        continue
      seen := seen.insert c.name c
      if let .thmInfo _ := c then proofs := proofs + 1
      cs := cs.insert c.name c
    batches := batches.push cs
  let base ← importModules imports {}
  for mod in names do
    if base.header.moduleNames.contains mod then
      throw <| IO.userError s!"Local module already imported: {mod}"
  let mut env := base
  let mut replayed := 0
  -- Preserve private namespaces between modules. Reset the elaborator's
  -- table of user-facing names while retaining the checked kernel environment.
  for cs in batches do
    env ← (Environment.ofKernelEnv env.toKernelEnv).replay cs
    for (name, c) in cs do
      unless c.isUnsafe || c.isPartial do
        unless (env.toKernelEnv.find? name).isSome do
          throw <| IO.userError s!"Absent from replayed environment: {name}"
        replayed := replayed + 1
  IO.println s!"Kernel replay covered {replayed} local declarations across {mods.length} modules."
  IO.println s!"The source modules contain {proofs} theorem declarations including auxiliary results."
  for n in [`Cubic.girth_eight, `Cubic.prescribed_girth, `Cubic.every_girth] do
    unless (env.find? n).isSome && (base.find? n).isNone do
      throw <| IO.userError s!"Failed to replay {n}"
    let (_, s) := ((CollectAxioms.collect n).run env).run {}
    unless s.axioms.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throw <| IO.userError s!"Unexpected dependencies of {n}: {s.axioms}"
    IO.println s!"{n} {s.axioms}"
