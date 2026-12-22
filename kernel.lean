import Lean
import Lean.Replay

/-!
Run after the generated imports. The module list and headline names are
supplied by replay.py. Adapted from the pinned Wilson VerifyJoint.lean.
Changes: the boundary is the pinned YM library, the selected roots and
module set are P1, and all name collisions are rejected. There is no
challenge statement comparison. See sources/YM-NOTICE.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace P1Replay
open Lean Elab Command

def kernelCheck (localModules roots : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  if roots.isEmpty || localModules.isEmpty then throwError "empty audit"
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  let mut external : NameSet := {}
  for n in roots do
    let some (.thmInfo _) := env.checked.get.find? n | throwError "not a theorem: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "unexpected axioms at {n}: {axs}"
    logInfo m!"P1_AXIOMS {n} {axs}"
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some d := env.checked.get.find? n | throwError "unknown dependency: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "owner missing: {n}"
    if !localModules.contains env.header.modules[idx.toNat]!.module then
      external := external.insert n
      continue
    if d.isUnsafe || d.isPartial then throwError "unsafe/partial: {n}"
    if d matches .axiomInfo _ then throwError "project axiom: {n}"
    localDecls := localDecls.insert n d
    todo := todo ++ d.getUsedConstantsAsSet.toArray
    if let .inductInfo i := d then todo := todo ++ i.all.toArray
  let deps := env.header.modules.filterMap fun m =>
    if localModules.contains m.module then none else some ({module := m.module} : Import)
  let fresh ← liftIO <| importModules deps {}
  for m in fresh.header.modules do
    if localModules.contains m.module then throwError "base contaminated: {m.module}"
  for n in external do
    let some ext := fresh.checked.get.find? n | throwError "missing external: {n}"
    let some old := env.checked.get.find? n | throwError "lost external: {n}"
    unless ext.type == old.type && ext.levelParams == old.levelParams do
      throwError "external type mismatch: {n}"
  for (n, _) in localDecls do
    if (fresh.checked.get.find? n).isSome then throwError "name collides with base: {n}"
  let verified ← liftIO <| fresh.replay localDecls
  for n in roots do
    let some (.thmInfo d) := localDecls[n]? | throwError "foreign root: {n}"
    let some (.thmInfo v) := verified.checked.get.find? n | throwError "lost theorem: {n}"
    unless v.type == d.type && v.levelParams == d.levelParams && v.value == d.value do
      throwError "kernel returned a different theorem: {n}"
  logInfo m!"P1_KERNEL_PASS roots={roots.size} project={localDecls.size} external={external.size}"

end P1Replay
