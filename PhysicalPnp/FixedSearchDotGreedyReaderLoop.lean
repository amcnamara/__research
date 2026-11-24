import PhysicalPnp.FixedSearchDotGreedyReaderCore
import PhysicalPnp.FixedSearchDotWitnessSolve

/-! Finite control for any ordered greedy pin of the spaced dot family.
The leading nonzero-name pins count the queried coordinate in unary.
One advancing cursor consumes this count alongside the gate groups.
A fresh cursor handles coordinates in the data portion of the witness. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open DotWitness (width data node row gate products)

inductive Phase where
  | boot | hunt | count
  | left (p : Option Bool) | second (p : Option Bool) (a : Bool) | third (p : Option Bool) (a : Bool)
  | fourth (p : Option Bool) | nextGate (p : Option Bool)
  | terminal | seekBackup | index | fetch (last : Bool)
  deriving DecidableEq, Fintype, Repr

def cursor : Phase → Reg
  | .boot | .left _ => .left
  | .count | .terminal | .index => .count
  | .seekBackup | .fetch _ => .backup
  | _ => .right

def dispatch : Phase → Info → Bool ⊕ Phase
  | .boot, .unary _ zero => .inr (if zero then .hunt else .boot)
  | .hunt, .triple _ => .inr .count
  | .hunt, _ => .inr .hunt
  | .count, .unary _ zero => .inr (.left (if zero then some false else none))
  | .left p, .unary a _ => .inr (.second p a)
  | .second p a, .triple _ => .inr (.third p a)
  | .third p a, .triple b => .inr (.fourth (p.map (fun v => v ^^ (a && b))))
  | .fourth p, .triple _ => .inr (.nextGate p)
  | .nextGate none, .triple _ => .inr .count
  | .nextGate (some p), .triple _ => .inr (.left (some p))
  | .nextGate none, _ => .inr .terminal
  | .nextGate (some p), _ => .inl p
  | .terminal, .unary _ true => .inl false
  | .terminal, .unary _ false => .inr .seekBackup
  | .seekBackup, .unary _ zero => .inr (if zero then .index else .seekBackup)
  | .index, .unary _ zero => .inr (.fetch zero)
  | .fetch true, .unary a _ => .inl (!a)
  | .fetch false, .unary _ _ => .inr .index
  | _, _ => .inl false

def driver : Driver Phase := ⟨cursor,dispatch,fun _ => false⟩

def PositivePins (cs : CNF (Fin d)) := ∀ c ∈ cs, ∃ (j : Fin d) (s : Bool), j.val ≠ 0 ∧ c = [(j,s)]

def units (is : List (Fin n)) (a : Bits n) : CNF (Fin (width n)) := is.map (fun i => [(data i,a i)])
def gates (is : List (Fin n)) (b : Bits n) : CNF (Fin (width n)) := is.flatMap (fun i => gate i (b i))
def parity (is : List (Fin n)) (a b : Bits n) := (is.map (products a b)).foldr Bool.xor false

theorem positive_tail {c : CNF.Clause (Fin d)} {cs} (ok : PositivePins (c::cs)) : PositivePins cs :=
  fun r hr => ok r (List.mem_cons_of_mem _ hr)

theorem head_nonzero {c : CNF.Clause (Fin d)} {cs} (ok : PositivePins (c::cs)) :
    ∃ s, summary c = .unary s false := by
  obtain ⟨j,s,different,rfl⟩ := ok c List.mem_cons_self
  exact ⟨s,by simp [different]⟩

theorem zero_unit {d : ℕ} [NeZero d] (s : Bool) : summary ([(0,s)] : CNF.Clause (Fin d)) = .unary s true := by
  simp

theorem boot_pins [NeZero d] (cs : CNF (Fin d)) (ok : PositivePins cs) (z : Bool) {L R C B out}
    (run : Rows driver .hunt L R C B out) :
    Rows driver .boot (cs ++ [(0,z)] :: L) R C B out := by
  induction cs with
  | nil => exact .leftNext rfl (by rw [zero_unit]; rfl) run
  | cons c cs ih =>
    obtain ⟨s,h⟩ := head_nonzero ok
    exact .leftNext rfl (by rw [h]; rfl) (ih (positive_tail ok))

theorem backup_pins [NeZero d] (cs : CNF (Fin d)) (ok : PositivePins cs) (z : Bool) {L R C B out}
    (run : Rows driver .index L R C B out) :
    Rows driver .seekBackup L R C (cs ++ [(0,z)] :: B) out := by
  induction cs with
  | nil => exact .backupNext rfl (by rw [zero_unit]; rfl) run
  | cons c cs ih =>
    obtain ⟨s,h⟩ := head_nonzero ok
    exact .backupNext rfl (by rw [h]; rfl) (ih (positive_tail ok))

theorem read_data (is : List (Fin n)) (a : Bits n) (cs : CNF (Fin (width n))) (ok : PositivePins cs)
    (within : cs.length < is.length) (z : Bool) (L R C B : CNF (Fin (width n))) :
    Rows driver .index L R (cs ++ [(0,z)]::C) (units is a ++ B) (!((is.map a)[cs.length]?.getD false)) := by
  induction is generalizing cs with
  | nil => simp at within
  | cons i is ih =>
    cases cs with
    | nil => exact .countNext rfl (by rw [zero_unit]; rfl) (.backupStop rfl rfl)
    | cons c cs =>
      obtain ⟨s,h⟩ := head_nonzero ok
      have later := ih cs (positive_tail ok) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using within)
      exact .countNext rfl (by rw [h]; rfl) (.backupNext rfl rfl later)

theorem tail_gate (p : Option Bool) (i : Fin n) (a b : Bool) {L R C B : CNF (Fin (width n))} {out : Bool}
    (run : Rows driver (.nextGate (p.map (fun q => q ^^ (a && b)))) L R C B out) :
    Rows driver (.left p) ([(data i,a)]::L)
      (row i b false true :: row i b true false :: row i b true true :: R) C B out := by
  have third : driver.dispatch (.third p a) (summary (row i b true false)) =
      .inr (.fourth (p.map (fun q => q ^^ (a && b)))) := by cases b <;> rfl
  exact .leftNext rfl rfl (.rightNext rfl rfl (.rightNext rfl third (.rightNext rfl rfl run)))

theorem active (is : List (Fin n)) (a b : Bits n) (acc : Bool) {L R C B : CNF (Fin (width n))} :
    Rows driver (.nextGate (some acc)) (units is a ++ L)
      (gates is b ++ [(node (Fin.last n),true)]::R) C B (acc ^^ parity is a b) := by
  induction is generalizing acc with
  | nil =>
    change Rows driver (.nextGate (some acc)) L ([(node (Fin.last n),true)]::R) C B (acc ^^ false)
    rw [Bool.xor_false]
    exact .rightStop rfl rfl
  | cons i is ih =>
    have go := tail_gate (some acc) i (a i) (b i) (ih (acc ^^ (a i && b i)))
    apply Rows.rightNext (p':=.left (some acc)) rfl rfl
    simpa only [units, gates, List.map_cons, List.flatMap_cons, List.append_assoc,
      parity, List.foldr_cons, products, Bool.xor_assoc] using go

end PhysicalPnp.FixedSearch.DotGreedyReader
