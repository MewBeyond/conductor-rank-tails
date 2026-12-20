import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Tails).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Tails").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Tails." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  for key in [`Tails.expect, `Tails.Factors, `Tails.Independent,
      `Tails.Conductor, `Tails.EllipticRHExplicitBound, `Tails.JOPHeightTail,
      `Tails.Covers, `Tails.JOPLocalDensity, `Tails.DensitySum,
      `Tails.WeakBSD, `Tails.Count, `Tails.Standard.Formula,
      `Tails.Standard.primitive, `Tails.Standard.H, `Tails.Standard.lambda,
      `Tails.Standard.primeSum, `Tails.Standard.tailBound, `Tails.Standard.momentBound,
      `Tails.Standard.classes, `Tails.Standard.high, `Tails.traceSquare,
      `Tails.sumTrace, `Tails.singularTrace, `Tails.rowBound,
      `Tails.rowZero, `Tails.crtIndependent, `Tails.weightMajor,
      `Tails.weightMass, `Tails.massBound, `Tails.reproduce,
      `Tails.transfer, `Tails.weightedMoment, `Tails.moment,
      `Tails.omitted, `Tails.variance, `Tails.shortMoment,
      `Tails.shortInterval, `Tails.progression, `Tails.mestre,
      `Tails.heightTail, `Tails.heightMoment, `Tails.stripWidth,
      `Tails.budget, `Tails.periodCost, `Tails.dyadicHeight,
      `Tails.endpoints, `Tails.dyadicConductor, `Tails.absorb,
      `Tails.conductorMixed, `Tails.conductorTail, `Tails.conductorMoment,
      `Tails.partialSummation, `Tails.algebraicHeight, `Tails.algebraicConductor,
      `Tails.Standard.legendre_period, `Tails.Standard.fejer_kernel, `Tails.Standard.formula_iff,
      `Tails.Standard.local_iff, `Tails.Standard.exceptional_iff, `Tails.Standard.by_height,
      `Tails.Standard.by_conductor] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
