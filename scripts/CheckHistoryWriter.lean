import PhysicalPnp.HistoryWriterNative
import PhysicalPnp.HistoryHornRaw
import PhysicalPnp.HistoryBoundaryLinear
import PhysicalPnp.HistoryBoundaryConjunction
import PhysicalPnp.HistoryBoundaryOrderedLift
import PhysicalPnp.HistoryBoundaryCodeCapacity
import PhysicalPnp.HistoryBoundaryDegreeTrials
import PhysicalPnp.HistoryBoundaryFaultTolerant
import PhysicalPnp.HistoryBoundaryQuarterCode
import PhysicalPnp.SpectralRawFormula

/-! Run with `lake env lean -DwarningAsError=true --run scripts/CheckHistoryWriter.lean`.
The same finite table writes both files. The two-state local rule copies
its central input and accepts state one. The example has one input bit,
one transition row and no witness slots. Three initial cursor increments
supply those public bounds. The general polynomial preamble and the native
verifier reduction are proved by HistoryWriter.Native.verifier. -/

open PhysicalPnp PhysicalPnp.HistoryWriter PhysicalPnp.ConeLoader
open PhysicalPnp.HistoryWriter.Stream PhysicalPnp.HistoryWriter.RecordProgram
open PhysicalPnp.HistoryWriter.Transitions

private def device : LocalDevice where
  State := Fin 2
  load _ m := if m=.bit true then 1 else 0
  tick _ center _ := center
  read q := decide (q=1)
  quiescent := rfl

private def setBounds : Graph (Option Reg) (Fin 3) := fun i=>
  .point (some (![Reg.depth,.interior,.input] i)) (fun _=>.bump (
    if h : i.val+1<3 then some ⟨i.val+1,h⟩ else none))

/-- A whole rightward seek retains its target. Avoid reinterpreting the
same clause program at every site of a scan. An unchanged tape cell
requires no array update. Both optimizations still count each head step. -/
private structure Step (Q R : Type) where
  move : Direction
  state : Tape.Mode Q R ⊕ Bool
  write : Option (Tape.Cell R)
  cache : Option (Option R)

private def micro [DecidableEq R] (G : Graph R Q) (start : Option Q) (q : Tape.Mode Q R)
    (c : Tape.Cell R) (cache : Option (Option R)) : Step Q R :=
  match q with
  | .seek p =>
    let addr := match cache with | some used=>used | none=>Tape.target G p
    if Tape.busy c addr then ⟨.right,.inl (.seek p),none,some addr⟩
    else
      let action := Tape.found G p c
      ⟨action.move,action.next,some action.write,none⟩
  | .home _ =>
    let action := (Tape.table G start).act q c
    ⟨action.move,action.next,none,none⟩
  | _ =>
    let action := (Tape.table G start).act q c
    ⟨action.move,action.next,some action.write,none⟩

private def Step.instruction (step : Step Q R) (c : Tape.Cell R) : Instr (Tape.Mode Q R) (Tape.Cell R) :=
  ⟨step.move,step.state,step.write.getD c⟩

private theorem same_instruction [DecidableEq R] (G : Graph R Q) (start : Option Q)
    (q : Tape.Mode Q R) (c : Tape.Cell R) (cache : Option (Option R))
    (valid : ∀ p addr,q=.seek p → cache=some addr → addr=Tape.target G p) :
    (micro G start q c cache).instruction c=(Tape.table G start).act q c := by
  cases q with
  | boot=>rfl
  | erase r p=>simp only [micro,Tape.table,Step.instruction]; split <;> rfl
  | home p=>simp only [micro,Tape.table,Step.instruction]; split <;> rfl
  | seek p=>
    cases cache with
    | none=>simp only [micro,Tape.table,Step.instruction]; split <;> rfl
    | some addr=>obtain rfl:=valid _ _ rfl rfl; simp only [micro,Tape.table,Step.instruction]; split <;> rfl

/-- A cached address is retained only on the same seek. At every other
transition the next source instruction will choose its own address. -/
private theorem next_cache [DecidableEq R] (G : Graph R Q) (start : Option Q)
    (q : Tape.Mode Q R) (c : Tape.Cell R) (cache : Option (Option R))
    (valid : ∀ p addr,q=.seek p → cache=some addr → addr=Tape.target G p) :
    let step:=micro G start q c cache
    ∀ p addr,step.state=.inl (.seek p) → step.cache=some addr → addr=Tape.target G p := by
  cases q with
  | boot | erase | home=>simp [micro]
  | seek p=>
    cases cache with
    | none=>simp only [micro]; split <;> simp_all
    | some addr=>obtain rfl:=valid _ _ rfl rfl; simp only [micro]; split <;> simp_all

private structure Observation where
  steps : ℕ
  pos : ℤ
  marks : List Mark

private def simulate (G : Graph (Option Reg) Q) (start : Option Q) (x : Word) : Option Observation := Id.run do
  let table := Tape.table G start
  let mut cells := Array.ofFn (fun j : Fin 512=>table.input (layout x [] j.val))
  let mut pos : ℤ := 0
  let mut pc : Tape.Mode Q (Option Reg) ⊕ Bool := .inl table.start
  let mut cache := none
  for tick in [0:250000] do
    match pc with
    | .inr halted => return if halted then some ⟨tick,pos,cells.toList.map Tape.Cell.out⟩ else none
    | .inl q =>
      let address := pos.toNat
      let mem := cells
      if pos<0 then return none
      if h : address<mem.size then
        let step := micro G start q mem[address] cache
        if let some value := step.write then cells := mem.set address value h
        cache := step.cache
        pc := step.state
        pos := pos+step.move.offset
      else return none
  return none

private def checked (b : Bool) : IO Unit := do
  let x := [b]
  let clauses := Loader.program device (Equiv.refl (Fin 2))
  let body := Nested.Script.seq clauses.program (RecordCode.text [false])
  let code := Compose.seq setBounds body.code body.start
  let start := Compose.toSecond body.start (some (0 : Fin 3))
  let some result := simulate code start x | throw (IO.userError "Tape escaped its test budget or failed to halt")
  let rawMarks := result.marks.takeWhile (·!=.delimiter)
  let some raw := rawMarks.mapM (fun | .bit v=>some v | _=>none) | throw (IO.userError "Invalid output mark")
  let expected := Logical.file device (Equiv.refl (Fin 2)) x 0 1 0
  unless result.pos==0 && raw==expected &&
      (result.marks.drop raw.length)==.delimiter::List.replicate (511-raw.length) .blank do
    throw (IO.userError "Incorrect head position, serialized record, or trailing tape")
  let some packed := SpectralRawFormula.parse raw | throw (IO.userError "Parser rejected the emitted file")
  let sat := (List.range (2^packed.names.length)).any (fun mask=>packed.formula.eval (fun i=>mask.testBit i.val))
  let (horn,scans) := Horn.read raw
  let (ticks,length) := if b then (208607,455) else (206785,453)
  unless result.steps==ticks && raw.length==length && packed.formula.length==12 && sat==b && horn==sat do
    throw (IO.userError "Unexpected native steps, file size, clause count, or SAT verdict")
  IO.println s!"Input {b}, SAT {sat}. The head halted at the origin after {result.steps} steps. The parsed file has {raw.length} bits, {packed.formula.length} clauses, and {packed.names.length} variables. Horn propagation took {scans} scans."

private def hornBoundary : IO Unit := do
  for (d,expected) in [(2,56),(4,236)] do
    let word := Logical.file device (Equiv.refl (Fin 2)) [] 1 d (d-1)
    let some clauses := HistoryCNF.parse word | throw (IO.userError "Malformed one-witness history")
    let count := Horn.exceptions clauses
    unless clauses.length==expected && count==2 && clauses.all (fun c=>c.length≤4) do
      throw (IO.userError "Unexpected number of certificate exceptions or width of an emitted clause")
    IO.println s!"With one witness slot and depth {d}, {count} of {clauses.length} clauses were non-Horn."

private def signedBranches : IO Unit := do
  let p : Word := [true]
  let q : Word := [false,true]
  let choice := [(p,true),(q,true)]
  let pinP := [(p,false)]
  let pinQ := [(q,false)]
  let no := Horn.read (BinarySATRaw.code [choice,pinP,pinQ])
  let yes := Horn.read (BinarySATRaw.code [choice,pinP])
  unless no==(false,4) && yes==(true,4) && Horn.read []==(false,0) &&
      Horn.read (BinarySATRaw.code [])==(true,1) && Horn.read (BinarySATRaw.code [[]])==(false,1) do
    throw (IO.userError "Unexpected propagation result or scan count on the signed or empty files")
  IO.println s!"A two-variable choice with both variables pinned false was unsatisfiable in {no.2} scans. Removing the second pin made it satisfiable in {yes.2}."

private def idleDevice : LocalDevice where
  State := Fin 1
  load _ _ := 0
  tick _ _ _ := 0
  read _ := false
  quiescent := rfl

private def idleWitnesses : IO Unit := do
  for w in List.range 4 do
    let word := Logical.file idleDevice (Equiv.refl (Fin 1)) [] w w 0
    let some packed := SpectralRawFormula.parse word | throw (IO.userError "Malformed rejecting history")
    let leaves := (Horn.branches packed.formula).length
    let (yes,scans) := Horn.read word
    unless !yes && leaves==6^w && leaves≤scans do
      throw (IO.userError "Incorrect leaf count or propagation cost for unused witness slots")
    IO.println s!"The rejecting control with {w} unused witness slots generated {leaves} Horn leaves and made {scans} propagation scans."

private def correlated : IO Unit := do
  let C := HistoryBoundaryCorrelations.device
  let witnesses : List Word := [[],[false],[true]]
  for t in [4,8,16,32] do
    let exact : List (List Bool × ℕ) := witnesses.map fun w =>
      contract C.tick t (segment (Verification.loadPair C [false] w) (-(t:ℤ)) (2*t+1))
    let possible := contract HistoryBoundaryCorrelations.possibleRule t
      (segment HistoryBoundaryCorrelations.seed (-(t:ℤ)) (2*t+1))
    unless exact.all (fun row => row==([false],t^2)) && possible==([true],t^2) do
      throw (IO.userError "Incorrect exact XOR history or independent-site range")
    IO.println s!"At {t} ticks all three legal witnesses gave zero. The site-range model admitted one after {possible.2} local updates."

private def wordsThrough : ℕ → List Word
  | 0 => [[]]
  | n+1 => [] :: (wordsThrough n).flatMap (fun z => [false::z,true::z])

private def linearSearch : IO Unit := do
  let C := HistoryBoundaryCorrelations.device
  let allWords := wordsThrough 6
  for (d,wanted,hits) in [(7,true,62),(8,false,0)] do
    let (yes,calls) := HistoryBoundaryCorrelations.evaluate [false] 6 d
    let accepted := allWords.countP fun z =>
      let window := segment (Verification.loadPair C [false] z) (-(d:ℤ)) (2*d+1)
      (contract HistoryBoundaryCorrelations.xorRule d window).1==[true]
    unless allWords.length==127 && accepted==hits && yes==wanted && calls==7*d^2 do
      throw (IO.userError "The linear trajectory basis disagrees with exhaustive witness evolution")
    IO.println s!"At depth {d}, seven trajectories gave SAT {yes} in {calls} local updates. Exactly {accepted} of all {allWords.length} allowed words accepted."

private def orderedSearch : IO Unit := do
  let C := HistoryBoundaryConjunction.device
  let words := wordsThrough 6
  for (x,d,wanted) in [([],6,true),([false],7,false)] do
    let (yes,calls) := HistoryBoundaryMonotone.evaluate C x 6 d
    let accepted := words.filter fun z =>
      let window := segment (Verification.loadPair C x z) (-(d:ℤ)) (2*d+1)
      (contract HistoryBoundaryConjunction.rule d window).1==[true]
    unless yes==wanted && calls==d^2 && accepted==(if wanted then [List.replicate 6 true] else []) do
      throw (IO.userError "The top trajectory disagrees with exhaustive conjunction verification")
    IO.println s!"At conjunction depth {d}, one extremal run gave SAT {yes} in {calls} updates. Of 127 legal words, {accepted.length} accepted."
  let d := 8
  let exact := fun i => ({HistoryBoundaryCorrelations.seed i} : Finset Bool)
  let mixed := fun i => HistoryBoundaryOrderedLift.range (HistoryBoundaryCorrelations.seed i)
  let update := HistoryBoundaryOrderedLift.step HistoryBoundaryCorrelations.xorRule
  let result := fun row => (contract update d (segment row (-(d:ℤ)) (2*d+1))).1
  unless result exact==[{false}] && result mixed==[{false,true}] do
    throw (IO.userError "The ordered gate lost a definite state or misreported the joined range")
  IO.println "The same increasing gate gave only zero for the definite XOR input and both bits for the joined boundary at depth eight."

private def encodedCells : IO Unit := do
  let code := HistoryBoundaryCodeCapacity.layout (q := 6) (b := 4) (by decide)
  let table : Rule (Fin 6) := fun l m r => l + 2*m + 3*r
  let gate := HistoryBoundaryCodeCapacity.transition code table
  let detect := fun s : Fin 6 => decide (s.val % 2 = 0)
  let readout := HistoryBoundaryCodeCapacity.read code detect
  let states := List.finRange 6
  for s in states do
    unless (code s).card == 2 && readout (code s) == detect s do
      throw (IO.userError "Incorrect word weight or readout for a middle-layer state")
    for t in states do
      for u in states do
        unless gate (code s) (code t) (code u) == code (table s t u) do
          throw (IO.userError "The increasing gate disagrees with the original six-state table")
  unless Nat.fast_choose 103 51 < 2^100 && 2^100 ≤ Nat.fast_choose 104 52 do
    throw (IO.userError "Unexpected middle-layer capacity near 100 logical bits")
  IO.println "Four binary ports carried six states. All 216 encoded transitions agreed. The middle layer crosses the 100-logical-bit threshold at 104 ports."

private def degreeSearch : IO Unit := do
  let fixed := HistoryBoundaryDegree.words 10 2
  let variableLength := HistoryBoundaryDegree.trials 10 2
  let device := HistoryBoundaryDegree.lengthControl
  unless fixed.length == 56 && variableLength.length == 231 &&
      HistoryBoundaryDegree.findWord device [] 1 1 0 == some [false] &&
      HistoryBoundaryDegree.evaluate device [] 1 1 0 == (true, 2) do
    throw (IO.userError "Incorrect quadratic witness trials or degree-zero recovery across lengths")
  IO.println "The quadratic search generated 56 ten-bit words and 231 words across all lengths through ten. The degree-zero control recovered a one-bit zero after the empty word failed."

/-- Reverse one named port in each of the two repetition blocks. Every
clean logical output thereby loses a one and gains a spurious one. -/
private def damage (cell : Finset (Bool × Fin 3)) : Finset (Bool × Fin 3) :=
  if (false, 0) ∈ cell then insert (true, 0) (cell.erase (false, 0))
  else insert (false, 0) (cell.erase (true, 0))

private def protectedXor : LocalDevice :=
  @HistoryBoundaryFaultTolerant.device HistoryBoundaryCorrelations.device
    (inferInstanceAs (DecidableEq Bool)) 1 1

private def damagedTrajectories : IO Unit := do
  for bit in [false,true] do
    let clean := HistoryBoundaryFaultTolerant.block 1 1 bit
    let dirty := damage clean
    unless (clean \ dirty).card == 1 && (dirty \ clean).card == 1 do
      throw (IO.userError "The injected fault did not change both ports")
  let mut matchedRuns := 0
  for d in [4,7,8] do
    for w in wordsThrough 3 do
      let original : ℤ → Bool := Verification.loadPair HistoryBoundaryCorrelations.device [false] w
      let encoded := Verification.loadPair protectedXor [false] w
      let clean := contract HistoryBoundaryCorrelations.xorRule d (segment original (-(d:ℤ)) (2*d+1))
      let damaged := contract (fun l m r => damage (protectedXor.tick l m r)) d
        (segment (fun i => damage (encoded i)) (-(d:ℤ)) (2*d+1))
      unless damaged.1.map protectedXor.read == clean.1 && damaged.2 == clean.2 do
        throw (IO.userError "A damaged local history disagrees with the clean XOR line")
      matchedRuns := matchedRuns+1
  IO.println s!"All {matchedRuns} noisy XOR trajectories matched the clean verdicts and update counts after one erasure and one insertion at every cell refresh, including loading."

private def quarterReceipts : IO Unit := do
  let table := Vector.ofFn (HistoryBoundaryQuarterCode.numberedCode (k := 2) (q := 4) (by decide))
  let code : Fin 4 → Finset (Fin 12) := fun i => table[i.val]
  let mut checkedReceipts := 0
  for bits in List.range (2^12) do
    let received : Finset (Fin 12) := Finset.univ.filter (fun i => bits.testBit i.val)
    for state in List.finRange 4 do
      let sent := code state
      if (sent \ received).card ≤ 1 && (received \ sent).card ≤ 2 then
        unless HistoryBoundaryCodeNoise.candidates code 1 received == {state} do
          throw (IO.userError "A quarter-budget receipt decoded to the wrong logical state")
        checkedReceipts := checkedReceipts+1
  unless checkedReceipts == 616 do
    throw (IO.userError "Unexpected number of admissible state and receipt pairs")
  IO.println "Among all 4,096 patterns of 12 ports, the four-state code correctly decoded every one of 616 state–receipt pairs with at most one loss and two insertions."

def main : IO Unit := do
  checked false
  checked true
  hornBoundary
  signedBranches
  idleWitnesses
  correlated
  linearSearch
  orderedSearch
  encodedCells
  degreeSearch
  damagedTrajectories
  quarterReceipts
