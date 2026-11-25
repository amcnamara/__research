import PhysicalPnp.RingTapeTriplesLayout

/-! At raw digit boundaries the physical register bank agrees with a
four-counter scan. On a complete unary field its output is exactly the
specified row list, with no truncation when the field fits in the input. -/
namespace PhysicalPnp.RingTapeTriples.Native

open RingTape HistoryWriter.Stream
open Std.Sat (CNF)

def runBits (p : Pass) (L : ℕ) : Word → Phase → Memory → Phase×Memory
  | [],q,s => (q,s)
  | b::xs,q,s => runBits p L xs (dispatch q b).1 (perform L s (ops p (dispatch q b).2))

theorem runBits_append (p : Pass) (L : ℕ) (u v : Word) (q : Phase) (s : Memory) :
    runBits p L (u++v) q s=let a:=runBits p L u q s;runBits p L v a.1 a.2 := by
  induction u generalizing q s with
  | nil => rfl
  | cons b u ih => exact ih _ _

private theorem read_preserved (s : Bank Reg) (v : ℕ) :
    observe (HistoryWriter.Stream.set s .read v)=observe s := by
  simp [observe,HistoryWriter.Stream.set,Function.update_of_ne]

theorem scan_agrees (w xs : Word) (p : Pass) (q : Phase) (s : Bank Reg) :
    let a:=Sweep.scan .read (fun t b=>(dispatch t b).1) (action p) w xs q s
    (a.1,observe a.2)=runBits p w.length xs q (observe s) := by
  induction xs generalizing q s with
  | nil => rfl
  | cons b xs ih =>
    dsimp only [Sweep.scan,runBits]
    rw [ih,action,commands_value,read_preserved]

theorem scanner_value (p : Pass) (w : Word) (s : Bank Reg) :
    observe ((scanner p).run w s)=(runBits p w.length w .top (observe s)).2 := by
  have h := congrArg Prod.snd (scan_agrees w w p .top (HistoryWriter.Stream.set s .read 0))
  simpa only [read_preserved] using h

def counters (x h a o : ℕ) : Counter → ℕ
  | .name=>x | .extent=>h | .stage=>a | .occ=>o

def store (x h a o : ℕ) (out : Word) : Memory := ⟨counters x h a o,out⟩

private theorem name_set (x h a o j : ℕ) : Function.update (counters x h a o) .name j=counters j h a o := by
  funext r;cases r <;> simp [counters,Function.update_of_ne]
private theorem extent_set (x h a o j : ℕ) : Function.update (counters x h a o) .extent j=counters x j a o := by
  funext r;cases r <;> simp [counters,Function.update_of_ne]
private theorem stage_set (x h a o j : ℕ) : Function.update (counters x h a o) .stage j=counters x h j o := by
  funext r;cases r <;> simp [counters,Function.update_of_ne]
private theorem occ_set (x h a o j : ℕ) : Function.update (counters x h a o) .occ j=counters x h a j := by
  funext r;cases r <;> simp [counters,Function.update_of_ne]

theorem reset_value (w : Word) (s : Bank Reg) :
    observe (zeros.run w s)=store 0 0 0 0 s.out := by
  rw [zeros,commands_value]
  unfold perform
  simp only [List.foldl_cons,List.foldl_nil,Cmd.perform,observe,store]
  congr 1;funext r;cases r <;> simp [counters,Function.update_of_ne]

theorem begin_value (p : Pass) (L x h a o : ℕ) (out : Word) (fit : a≤L) :
    perform L (store x h a o out) (ops p .beginRow)=
      store x h a o (out++(beginRows p a).flatMap rowBytes) := by
  cases p <;> simp [perform,ops,stageOps,pinOps,Cmd.perform,store,counters,beginRows,
    rowBytes,stageRow,pinned,fit,Nat.min_eq_right fit,List.append_assoc]

theorem end_value (p : Pass) (L x h a o : ℕ) (out : Word) (fit : a≤L) :
    perform L (store x h a o out) (ops p .endRow)=
      store x h (a+1) o (out++(endRows p a).flatMap rowBytes) := by
  cases p <;> simp [perform,ops,pinOps,Cmd.perform,store,stage_set,counters,endRows,
    rowBytes,pinned,Nat.min_eq_right fit,List.append_assoc]

def advanceExtent (p : Pass) (h i : ℕ) := if p=.extent then max h (i+1) else h
def afterName (p : Pass) (i : ℕ) := if p=.extent then i+1 else i

private theorem found_value (p : Pass) (L h a o : ℕ) (out : Word) (l : Fin n × Bool)
    (nameFits : l.1.val+1≤L) (stageFits : a≤L) (occFits : o≤L) :
    perform L (store l.1.val h a o out) (ops p (.literal l.2))=
      store (afterName p l.1.val) (advanceExtent p h l.1.val) (a+1) (o+1)
        (out++(foundRows p a o l).flatMap rowBytes) := by
  rcases l with ⟨i,s⟩
  simp only at nameFits
  have iFits : i.val≤L := by omega
  cases p <;> simp [perform,ops,stageOps,gateOps,Cmd.perform,store,name_set,extent_set,stage_set,
    occ_set,counters,afterName,advanceExtent,foundRows,Nat.min_eq_right nameFits,
    Nat.min_eq_right stageFits,Nat.min_eq_right occFits,Nat.min_eq_right iFits,
    rowBytes,stageRow,gatesAt,Nat.mul_succ,Nat.add_assoc,List.append_assoc]
  split
  · rename_i hh; simp [Nat.max_eq_right hh.le]
  · rename_i hh; simp [Nat.max_eq_left (Nat.le_of_not_gt hh)]

private theorem digits_loop (p : Pass) (L x h a o : ℕ) (out : Word) (s : Bool) (j : ℕ) (tail : Word) :
    runBits p L (List.replicate j true++tail) (.digit s) (store x h a o out)=
      runBits p L tail (.digit s) (store (x+j) h a o out) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ,List.cons_append,runBits,dispatch,ops,perform,List.foldl_cons,
      List.foldl_nil,Cmd.perform,store,counters,name_set] at ⊢
    exact (ih (x+1)).trans (by rw [Nat.add_right_comm x 1 j,Nat.add_assoc];rfl)

def literalBytes (l : Fin n × Bool) : Word := true::l.2::RingTapeSource.unary l.1.val

theorem literal_value (p : Pass) (L x h a o : ℕ) (out : Word) (l : Fin n × Bool)
    (nameFits : l.1.val+1≤L) (stageFits : a≤L) (occFits : o≤L) :
    runBits p L (literalBytes l) .row (store x h a o out)=
      (.row,store (afterName p l.1.val) (advanceExtent p h l.1.val) (a+1) (o+1)
        (out++(foundRows p a o l).flatMap rowBytes)) := by
  change runBits p L (RingTapeSource.unary l.1.val) (.digit l.2)
    (perform L (store x h a o out) [.clear .name])=_
  have restart : perform L (store x h a o out) [.clear .name]=store 0 h a o out := by
    simp [perform,Cmd.perform,store,name_set]
  rw [restart,RingTapeSource.unary,digits_loop,Nat.zero_add]
  change (Phase.row,perform L (store l.1.val h a o out) (ops p (.literal l.2)))=_
  rw [found_value p L h a o out l nameFits stageFits occFits]

end PhysicalPnp.RingTapeTriples.Native
