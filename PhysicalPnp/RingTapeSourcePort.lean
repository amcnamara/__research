import PhysicalPnp.RingTapeSourceCompare
import PhysicalPnp.HistoryWriterStreamPins

/-! Bytes can be supplied to the native rank pass in their original spelling.
A finite scanner finds the syntactic role at a supplied position by rereading the
prefix from the origin, without moving any of the three external position cursors. -/
namespace PhysicalPnp.RingTapeSource.Machine
open HistoryWriter.Stream RingTape BinarySATGrammar
open private delim from PhysicalPnp.HistoryWriterStreamGrid
open private raw from PhysicalPnp.HistoryWriterStreamPins

def role (w : Word) (i : ℕ) := (w.take i).foldl advance .top

inductive QueryPC | start | walk (q : State) | store (v : Bool) | one deriving Fintype

private def queryCode (p : Port) (test : State→Bool) : Graph Reg QueryPC
  | .start => .point .syntax fun _=>.reset (some (.walk .top))
  | .walk q => .point .syntax fun v=>if v.right (some (.ptr p)) then
      match v.raw with
      | .bit bit => .bump (some (.walk (advance q bit)))
      | _ => .stay (some (.store (test q)))
    else .stay (some (.store (test q)))
  | .store v => .point .flag fun _=>.reset (if v then some .one else none)
  | .one => .point .flag fun _=>.bump none

private theorem step_role (w : Word) (i : ℕ) (inside : i<w.length) :
    role w (i+1)=advance (role w i) (high w i) := by
  unfold role high
  rw [List.take_succ_eq_append_getElem inside,List.foldl_append,List.getElem?_eq_getElem inside]
  rfl

private theorem prefix_path (p : Port) (test : State→Bool) (w : Word) (s : Bank Reg)
    (i : ℕ) (goal : ℕ) (size : goal=min (s.reg (.ptr p)) w.length) (le : i≤goal) :
    Path (queryCode p test) w (some (.walk (role w i))) (HistoryWriter.Stream.set s .syntax i)
      (goal-i+1) (some (.store (test (role w goal)))) (HistoryWriter.Stream.set s .syntax goal) := by
  generalize e : goal-i=k
  induction k generalizing i with
  | zero =>
    obtain rfl : i=goal := by omega
    apply Path.step
    by_cases h : i<s.reg (.ptr p)
    · have atEnd : i=w.length := by omega
      simp only [queryCode,next,view,at_,updated_reg,reduceCtorEq,if_false,if_true,h,decide_true,
        (delim w i).mpr atEnd]
      exact .nil _ _
    · simp only [queryCode,next,view,at_,updated_reg,reduceCtorEq,if_false,if_true,h,decide_false,
        Bool.false_eq_true]
      exact .nil _ _
  | succ k ih =>
    have before : i<goal := by omega
    have inside : i<w.length := by omega
    have below : i<s.reg (.ptr p) := by omega
    have cell : layout w [] i=.bit (high w i) := raw w i inside
    apply Path.step
    simp only [queryCode,next,view,at_,updated_reg,reduceCtorEq,if_false,if_true,below,
      decide_true,cell,doubled_set]
    rw [←step_role w i inside]
    exact ih (i+1) (by omega) (by omega)

private theorem store_path (p : Port) (test : State→Bool) (w : Word) (s : Bank Reg) (v : Bool) :
    Path (queryCode p test) w (some (.store v)) s (v.toNat+1) none
      (HistoryWriter.Stream.set s .flag v.toNat) := by
  cases v
  · exact .step (.nil _ _)
  · apply Path.step
    apply Path.step
    simp only [queryCode,next,updated_reg,if_true,doubled_set]
    exact .nil _ _

def classify (p : Port) (test : State→Bool) : Program Reg where
  Label := QueryPC
  code := queryCode p test
  entry := some .start
  run := fun w s =>
    let at_:=min (s.reg (.ptr p)) w.length
    HistoryWriter.Stream.set (HistoryWriter.Stream.set s .syntax at_) .flag (test (role w at_)).toNat
  clock := Budget.input+4
  changed := [.syntax,.flag]
  keeps := by
    intro w s i h
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    simp [h.1,h.2]
  executes := by
    intro w b
    let g:=min (b.reg (.ptr p)) w.length
    have front:=prefix_path p test w b 0 g rfl (Nat.zero_le _)
    have tail:=store_path p test w (HistoryWriter.Stream.set b .syntax g) (test (role w g))
    have combined:=front.append tail
    refine ⟨_,?_,Path.step combined⟩
    change (g-0+1+((test (role w g)).toNat+1))+1≤w.length+4
    have le : g≤w.length:=min_le_right _ _
    cases test (role w g) <;> simp <;> omega

@[simp] theorem role_clipped (w : Word) (i : ℕ) : role w (min i w.length)=role w i := by
  by_cases h:i≤w.length
  · simp [min_eq_left h]
  · have le:w.length≤ i:=by omega
    simp [role,min_eq_right le,List.take_of_length_le le]

theorem classify_correct (p : Port) (test : State→Bool) (w : Word) (s : Bank Reg) :
    ((classify p test).run w s).reg .flag=(test (role w (s.reg (.ptr p)))).toNat ∧
      ((classify p test).run w s).out=s.out := by simp [classify]

def structural : State→Bool | .top | .clause _ => true | _ => false

end PhysicalPnp.RingTapeSource.Machine
