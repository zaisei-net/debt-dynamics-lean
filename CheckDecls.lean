import Lean

/-!
# `lake exe checkdecls`

Checks that every declaration name listed in a file (one per line, as produced by
`leanblueprint web` in `blueprint/lean_decls`) exists in the library `DebtDynamics`.
It is called by the blueprint step of `leanprover-community/docgen-action`.

This replaces the external package `PatrickMassot/checkdecls`, whose last version
(April 2025) fails on Lean v4.36. Unlike that package, it imports only the library
`DebtDynamics` and not the `Challenge` library, whose statements share names with
`DebtDynamics.MainTheorems`.
-/

open Lean

def main (args : List String) : IO UInt32 := do
  let [file] := args
    | IO.println "usage: lake exe checkdecls <file with one declaration name per line>"
      return 1
  let path : System.FilePath := file
  unless ← path.pathExists do
    IO.println s!"Could not find declaration list {file}."
    return 1
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `DebtDynamics }] {}
  let mut ok := true
  for line in ← IO.FS.lines path do
    let name : String := String.ofList (line.toList.filter (fun c => !c.isWhitespace))
    if name == "" then continue
    unless env.contains (String.toName name) do
      IO.println s!"{name} is missing."
      ok := false
  return if ok then 0 else 1
