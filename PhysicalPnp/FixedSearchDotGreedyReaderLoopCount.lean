import PhysicalPnp.FixedSearchDotGreedyReaderLoop

/-! A consumed positive pin decrements the requested position. Reaching
zero on a gate starts a suffix dot product. If gates finish first, a fresh
data scan reads the remaining index. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open DotWitness (width data node row gate products)

def prediction (is ds : List (Fin n)) (a b : Bits n) (k : ℕ) : Bool :=
  if k ≤ is.length then parity (is.drop k) a b else !((ds.map a)[k-is.length-1]?.getD false)

private theorem step_index (i : Fin n) (is ds : List (Fin n)) (a b : Bits n) (k : ℕ) :
    prediction (i::is) ds a b (k+1) = prediction is ds a b k := by
  simp only [prediction, List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]

theorem countdown (is ds : List (Fin n)) (a b : Bits n)
    (cs full : CNF (Fin (width n))) (ok : PositivePins cs) (allOk : PositivePins full)
    (within : cs.length ≤ is.length+ds.length) (z last : Bool) (L R C B : CNF (Fin (width n))) :
    Rows driver (.nextGate none) (units is a ++ L) (gates is b ++ [(node (Fin.last n),true)]::R)
      (cs ++ [(0,z)]::C) (full ++ [(0,last)]::(units ds a ++ B)) (prediction is ds a b cs.length) := by
  induction is generalizing cs with
  | nil =>
    cases cs with
    | nil =>
      exact .rightNext rfl rfl (.countStop rfl (by rw [zero_unit]; rfl))
    | cons c cs =>
      obtain ⟨s,h⟩ := head_nonzero ok
      have valid : cs.length < ds.length := by simpa only [List.length_nil, Nat.zero_add, List.length_cons] using within
      have read := read_data ds a cs (positive_tail ok) valid z L R C B
      have backed := backup_pins full allOk last read
      have outcome : prediction [] ds a b (c::cs).length = !((ds.map a)[cs.length]?.getD false) := by
        simp [prediction]
      rw [outcome]
      exact .rightNext rfl rfl (.countNext rfl (by rw [h]; rfl) backed)
  | cons i is ih =>
    cases cs with
    | nil =>
      have run := active is a b (false ^^ (a i && b i)) (L:=L) (R:=R) (C:=C)
        (B:=full ++ [(0,last)]::(units ds a ++ B))
      have more := tail_gate (some false) i (a i) (b i) run
      apply Rows.rightNext (p':=.count) rfl rfl
      apply Rows.countNext (p':=.left (some false)) rfl (by rw [zero_unit]; rfl)
      simpa only [prediction, List.length_nil, Nat.zero_le, if_true, List.drop_zero,
        parity, List.map_cons, List.foldr_cons, products, Bool.false_xor] using more
    | cons c cs =>
      obtain ⟨s,h⟩ := head_nonzero ok
      have valid : cs.length ≤ is.length+ds.length := by simp only [List.length_cons] at within; omega
      have more := tail_gate none i (a i) (b i) (ih cs (positive_tail ok) valid)
      rw [List.length_cons, step_index]
      exact .rightNext rfl rfl (.countNext rfl (by rw [h]; rfl) more)

theorem right_skip (xs : CNF (Fin d)) {L R C B : CNF (Fin d)} {out : Bool}
    (neutral : ∀ c ∈ xs, driver.dispatch .hunt (summary c) = .inr .hunt)
    (done : Rows driver .hunt L R C B out) : Rows driver .hunt L (xs++R) C B out := by
  induction xs with
  | nil => exact done
  | cons x xs ih =>
    exact .rightNext rfl (neutral x List.mem_cons_self) (ih (fun c hc => neutral c (List.mem_cons_of_mem _ hc)))

theorem enter_first {c : CNF.Clause (Fin d)} {b : Bool} (ht : summary c = .triple b)
    {L R C B : CNF (Fin d)} {ans : Bool} (run : Rows driver (.nextGate none) L (c::R) C B ans) :
    Rows driver .hunt L (c::R) C B ans := by
  cases run with
  | rightNext _ cmd more => exact .rightNext rfl (by rw [ht] at cmd ⊢; exact cmd) more
  | rightStop _ cmd => rw [ht] at cmd; cases cmd
  | leftEnd h => cases h
  | leftStop h _ => cases h
  | leftNext h _ _ => cases h
  | countEnd h => cases h
  | countStop h _ => cases h
  | countNext h _ _ => cases h
  | backupEnd h => cases h
  | backupStop h _ => cases h
  | backupNext h _ _ => cases h

end PhysicalPnp.FixedSearch.DotGreedyReader
