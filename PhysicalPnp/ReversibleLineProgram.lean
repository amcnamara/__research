import PhysicalPnp.ReversibleLineSimulation

/-!
# Public opcodes and wiring for the reversible simulator

The gate emitter takes only two natural numbers, the public file length and
the simulated deadline. It uses list tails throughout. Each emitted record
stores an adjacent-pair position and one of four opcodes. The local device
appears only in the interpretation of the four tables.
-/

namespace PhysicalPnp.ReversibleLine

open private leftTable centerTable valueTable from PhysicalPnp.ReversibleLineHistory

inductive Opcode where
  | swap | left | center | write
  deriving Fintype, DecidableEq, Repr

structure Instruction where
  pos : ℕ
  op : Opcode
  deriving DecidableEq, Repr

def table {S : Type} [DecidableEq S] (z : S) (rule : Rule S) : Opcode → Equiv.Perm (Cell S × Cell S)
  | .swap => swapTable _
  | .left => controlled (leftTable z)
  | .center => controlled (centerTable z)
  | .write => controlled (valueTable z rule)

def decode {S : Type} [DecidableEq S] (z : S) (rule : Rule S) (r : Instruction) : Gate (Cell S) :=
  ⟨r.pos,table z rule r.op⟩

private def routeOnto (a : ℕ) (op : Opcode) : ℕ → List Instruction → List Instruction
  | 0, tail => ⟨a,op⟩ :: tail
  | d+1, tail => let g : Instruction := ⟨a+d+1,.swap⟩
    g :: routeOnto a op d (g::tail)

variable {S : Type} [DecidableEq S] (z : S) (rule : Rule S)

private theorem route_decode (a : ℕ) (op : Opcode) (gap : ℕ) (tail : List Instruction) :
    (routeOnto a op gap tail).map (decode z rule) =
      walk a (table z rule op) gap ++ tail.map (decode z rule) := by
  induction gap generalizing tail with
  | zero => rfl
  | succ d ih => simp [routeOnto,walk,ih,List.append_assoc,decode,table]

private def message (a b : ℕ) (op : Opcode) := routeOnto a op (b-a-1)

private def writeOnto (src : ℕ → ℕ) (base j : ℕ) (tail : List Instruction) :=
  let target := base+j
  message (src j) target .left (message (src (j+1)) target .center
    (message (src (j+2)) target .write tail))

private theorem write_decode (src : ℕ → ℕ) (base j : ℕ) (tail : List Instruction) :
    (writeOnto src base j tail).map (decode z rule) =
      write z rule (src j) (src (j+1)) (src (j+2)) (base+j) ++ tail.map (decode z rule) := by
  simp [writeOnto,message,write,route_decode,remote,table,List.append_assoc]

private def rowOnto (src : ℕ → ℕ) (base : ℕ) : ℕ → List Instruction → List Instruction
  | 0, tail => tail
  | j+1, tail => rowOnto src base j (writeOnto src base j tail)

private theorem row_decode (src : ℕ → ℕ) (base j : ℕ) (tail : List Instruction) :
    (rowOnto src base j tail).map (decode z rule) =
      sweepRow z rule src base j ++ tail.map (decode z rule) := by
  induction j generalizing tail with
  | zero => rfl
  | succ j ih => simp [rowOnto,sweepRow,ih,write_decode,List.append_assoc]

private def coneOnto : ℕ → (ℕ → ℕ) → ℕ → List Instruction → List Instruction
  | 0, _, _, tail => tail
  | t+1, src, base, tail => let w := 2*t+1
    rowOnto src base w (coneOnto t (base+·) (base+w) tail)

private theorem cone_decode (t : ℕ) (src : ℕ → ℕ) (base : ℕ) (tail : List Instruction) :
    (coneOnto t src base tail).map (decode z rule) =
      cone z rule t src base ++ tail.map (decode z rule) := by
  induction t generalizing src base with
  | zero => rfl
  | succ t ih => simp [coneOnto,cone,row_decode,ih,List.append_assoc]

/-- A concrete executable gate description. No input bits, machine states or gate
tables are consulted in choosing addresses or opcodes. -/
def program (n t : ℕ) : List Instruction :=
  let src := sourceIndex n t
  let base := firstFresh n t
  let k := answerSite t src base
  coneOnto t src base (if k=0 then [] else message 0 k .swap [])

theorem program_decode (D : LocalDevice) [DecidableEq D.State] (n t : ℕ) :
    (program n t).map (decode (D.load false .blank) D.tick) = circuit D n t := by
  simp only [program,circuit,cone_decode,bringHome]
  split <;> simp [message,remote,route_decode,table]

theorem program_resources (n t : ℕ) :
    (program n t).length ≤ 6*space n t*t^2+2*space n t ∧
    ∀ r ∈ program n t, r.pos+1<space n t := by
  let dummy : LocalDevice := {
    State := Unit
    load _ _ := ()
    tick _ _ _ := ()
    read _ := false
    quiescent := rfl }
  letI : DecidableEq dummy.State := inferInstanceAs (DecidableEq Unit)
  obtain ⟨fit,cap⟩ := circuit_resources dummy n t
  rw [←program_decode dummy] at fit cap
  refine ⟨by simpa using cap,fun r h => ?_⟩
  exact fit _ (List.mem_map.mpr ⟨r,h,rfl⟩)

end PhysicalPnp.ReversibleLine
