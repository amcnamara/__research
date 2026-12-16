import SafeFindLists

/-! Only proof automation. The kernel rechecks all program certificates. -/
open Lean Meta Elab Tactic
namespace SafeFind

private def rules : List (Name × Name) := [
  (``Prod.fst, ``Prog.left), (``Prod.snd, ``Prog.right), (``Prod.mk, ``Prog.pair),
  (``ite, ``Prog.test), (``Bool.not, ``Prog.neg), (``Bool.and, ``Prog.both),
  (``Bool.or, ``Prog.either), (``List.length, ``Prog.length),
  (``List.isEmpty, ``Prog.empty), (``List.take, ``Prog.take), (``List.getD, ``Prog.get),
  (``List.headD, ``Prog.head), (``List.tail, ``Prog.tail), (``List.cons, ``Prog.cons),
  (``HAppend.hAppend, ``Prog.append), (``List.flatten, ``Prog.flat),
  (``List.range, ``Prog.range), (``List.filter, ``Prog.filter), (``List.map, ``Prog.map),
  (``List.flatMap, ``Prog.flatMap), (``List.all, ``Prog.all), (``List.any, ``Prog.any),
  (``HAdd.hAdd, ``Prog.plus), (``HMul.hMul, ``Prog.times), (``HSub.hSub, ``Prog.minus)]

private def programRule (e : Expr) : MetaM Name := do
  if !e.isAppOfArity ``Prog 5 then throwError "expected Prog, got {e}"
  let fn := e.getAppArgs[4]!
  withLocalDeclD `arg e.getAppArgs[0]! fun x => do
    let b := (← zetaReduce (fn.beta #[x])).headBeta.consumeMData
    if b == x then return ``Prog.same
    if !b.containsFVar x.fvarId! then return ``Prog.lit
    if b.isAppOf ``BEq.beq then
      return if b.getAppArgs[0]!.isConstOf ``Bool then ``Prog.equal else ``Prog.eq
    if b.isAppOf ``Decidable.decide then
      return if b.getAppArgs[0]!.isAppOf ``LT.lt then ``Prog.lt else ``Prog.le
    if let some n := b.getAppFn.constName? then
      if let some r := rules.lookup n then return r
      if (← getEnv).contains (.str n "program") then return (.str n "program")
    throwError "need fixed program for {b.getAppFn} at {b}"

private partial def derive (m : MVarId) : MetaM Unit := m.withContext do
  let t ← instantiateMVars (← m.getType)
  let r ← programRule t
  let more ← m.applyConst r
  for child in more do
    unless ← child.isAssigned do derive child

elab "find_prog" : tactic => liftMetaTactic fun m => do
  derive m
  pure []

end SafeFind
