#!/usr/bin/env python3
"""Scan all project constants and trace the solution through its proof bodies.

Run Lean in non-module mode so that it can see imported theorem proofs.
Set GSC_TRACE=1 to print each local declaration used by the solution.
"""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCE = r"""import Lean
import Lake.Check.Util
import Solution

-- Keep this a non-module file so that theorem bodies are available.
open Lean

namespace GSCAudit

private def project (m : Name) : Bool :=
  (`GorensteinSymmetry).isPrefixOf m || m == `Solution

private def refs (c : ConstantInfo) : Array Name :=
  (Lake.Check.runForUsedConsts c (m := StateM (Array Name)) fun n ↦
    modify (·.push n)).run #[] |>.2

private def origin (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i.toNat]!

-- Check every reachable body, with no reliance on the imported axiom summaries.
private def walk (env : Environment) (roots : Array Name) (isSolution : Bool) : CoreM Unit := do
  let listNames := (← IO.getEnv "GSC_TRACE") == some "1"
  let mut queue := roots
  let mut visited : NameSet := {}
  let mut modules : NameSet := {}
  let mut count := 0
  let mut localCount := 0
  let mut stacksCount := 0
  let mut axioms : NameSet := {}
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if visited.contains n then continue
    visited := visited.insert n
    count := count + 1
    let some c := env.checked.get.find? n | throwError "absent body or constant: {n}"
    if isSolution && c.isUnsafe then throwError "unsafe in solution: {n}"
    let m := origin env n
    if (`StacksFrontier).isPrefixOf m || (`StacksCore).isPrefixOf m || (`Stacks).isPrefixOf m then
      stacksCount := stacksCount + 1
    if project m then
      localCount := localCount + 1
      modules := modules.insert m
      if isSolution && listNames then IO.println s!"used\t{m}\t{n}"
    if let .axiomInfo .. := c then axioms := axioms.insert n
    for r in refs c do
      unless visited.contains r do queue := queue.push r
  IO.println s!"roots={roots.size}, reachable={count}, project={localCount}, project modules={modules.toArray.size}, Stacks={stacksCount}, axioms={axioms.toArray}"
  if isSolution then
    for required in #[
        ``GorensteinSymmetry.allFieldsRefutation,
        ``GorensteinSymmetry.Part1.readOrdinaryAssignment_respects,
        ``GorensteinSymmetry.Part23.relationAssignmentPullback,
        ``GorensteinSymmetry.Part23.relationBlockData_nonempty,
        ``GorensteinSymmetry.Part23.RelationBlockData.fullyFaithful_L,
        ``GorensteinSymmetry.Part4.essImage_substF_of_testSL,
        ``GorensteinSymmetry.Part4.isEmpty_substF_iso_simple,
        ``GorensteinSymmetry.Part4.exists_step,
        ``GorensteinSymmetry.Part4.thetaStep,
        ``GorensteinSymmetry.Part4.corrSystem,
        ``GorensteinSymmetry.Part4.nonempty_part4Output_of_corrSystem,
        ``GorensteinSymmetry.Part4.nonempty_part4Output,
        ``GorensteinSymmetry.Part5.hasCounterexample_of_part4Output,
        ``GorensteinSymmetry.Part5.exists_amplitude_reduction_step,
        ``GorensteinSymmetry.Part5.hasCounterexample_of_tilting_with_serre_witness,
        ``GorensteinSymmetry.Ordinary.hasInjectiveDimensionLE_leftRegular_iff,
        ``GorensteinSymmetry.Ordinary.hasInjectiveDimensionLE_rightRegular_iff] do
      unless visited.contains required do throwError "missing from proof: {required}"
  unless axioms.toArray.size == 3 && [``propext, ``Classical.choice, ``Quot.sound].all axioms.contains do
    throwError "unexpected axioms"

private def requiredModules : Array Name := #[MODULE_NAMES]

#eval show CoreM Unit from do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut loaded : NameSet := {}
  let mut generated := 0
  let mut summary : NameSet := {}
  for m in env.header.moduleNames do
    if m == `Challenge then throwError "Challenge imported"
    if project m then loaded := loaded.insert m
  for name in requiredModules do
    unless loaded.contains name do throwError "project module missing from Solution: {name}"
  for (n, c) in env.constants.toList do
    let m := origin env n
    unless project m do continue
    if c.isUnsafe then
      unless n.toString.endsWith ".ctorIdx._impl" do throwError "unsafe: {n}"
      generated := generated + 1
    if let .axiomInfo .. := c then throwError "project axiom: {n}"
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom {a} for {n}"
      summary := summary.insert a
    roots := roots.push n
  IO.println s!"project modules loaded={loaded.toArray.size}, declarations={roots.size}, generated unsafe ctorIdx={generated}, collected axioms={summary.toArray}"
  walk env #[``GorensteinSymmetry.Challenge.allFieldsRefutation] true
  walk env roots false

end GSCAudit
"""


def main():
    paths = sorted((ROOT / "GorensteinSymmetry").rglob("*.lean"))
    modules = ["GorensteinSymmetry", "Solution"]
    modules.extend(".".join(p.relative_to(ROOT).with_suffix("").parts) for p in paths)
    names = ", ".join("`" + name for name in modules)
    source = SOURCE.replace("MODULE_NAMES", names)
    result = subprocess.run(
        ["lake", "env", "lean", "-j1", "--stdin"], cwd=ROOT,
        input=source, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="")
    if result.returncode or "roots=1," not in result.stdout or result.stdout.count("reachable=") < 2:
        raise SystemExit("Axiom or dependency scan failed")


if __name__ == "__main__":
    main()
