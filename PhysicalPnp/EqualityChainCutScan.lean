import PhysicalPnp.EqualityChainCutEnergy

/-! Verify the score of a compact constant-assignment cut directly on the
original binary CNF representation. One pass over the framed literal stream
suffices. Variable-name digits are consumed without decoding the names. -/

namespace PhysicalPnp.EqualityChainCut
open LocalReferenceSpin (Formula)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

inductive Cursor
  | clauses (bad : ℕ)
  | literals (bad : ℕ) (hit : Bool)
  | sign (bad : ℕ) (hit : Bool)
  | digits (bad : ℕ) (hit : Bool)
  | digit (bad : ℕ) (hit : Bool)
  | done (bad : ℕ)
  | invalid
  deriving DecidableEq

def advance (guess : Bool) : Cursor → Bool → Cursor
  | .clauses k,true => .literals k false
  | .clauses k,false => .done k
  | .literals k h,true => .sign k h
  | .literals k h,false => .clauses (k+if h then 0 else 1)
  | .sign k h,s => .digits k (h || (guess==s))
  | .digits k h,true => .digit k h
  | .digits k h,false => .literals k h
  | .digit k h,_ => .digits k h
  | .done _,_ | .invalid,_ => .invalid

def scan (guess : Bool) (word : Word) (start : Cursor := .clauses 0) := word.foldl (advance guess) start

def score (guess : Bool) (word : Word) : Option ℤ :=
  match scan guess word with
  | .done bad => some (4*(bad:ℤ)-2)
  | _ => none

private theorem digits (guess h : Bool) (k : ℕ) (xs : List Bool) :
    scan guess (frame (fun b => [b]) xs) (.digits k h) = .literals k h := by
  induction xs with | nil => rfl | cons x xs ih => exact ih

private theorem literal (guess h : Bool) (k : ℕ) (l : ℕ×Bool) :
    scan guess (emitLiteral l) (.sign k h) = .literals k (h || (guess==l.2)) :=
  digits guess _ k l.1.bits

private theorem clause (guess h : Bool) (k : ℕ) (c : Std.Sat.CNF.Clause ℕ) :
    scan guess (frame emitLiteral c) (.literals k h) =
      .clauses (k+if h || c.eval (fun _ => guess) then 0 else 1) := by
  induction c generalizing h with
  | nil => simp [scan,frame,advance,Std.Sat.CNF.Clause.eval]
  | cons l rest ih =>
    change scan guess (emitLiteral l ++ frame emitLiteral rest) (.sign k h) = _
    rw [show scan guess (emitLiteral l ++ frame emitLiteral rest) (.sign k h) =
      scan guess (frame emitLiteral rest) (scan guess (emitLiteral l) (.sign k h)) by
        exact List.foldl_append ..,literal,ih]
    have assoc : ∀ x y z : Bool,((x||y)||z)=(x||(y||z)) := by decide
    exact congrArg (fun z : Bool => Cursor.clauses (k+if z then 0 else 1))
      (assoc h (guess==l.2) (rest.any (fun x => guess==x.2)))

private theorem formulaScan (guess : Bool) (k : ℕ) (F : Std.Sat.CNF ℕ) :
    scan guess (emitFormula F) (.clauses k) = .done (k+(F.filter (fun c => !c.eval (fun _ => guess))).length) := by
  induction F generalizing k with
  | nil => simp [scan,emitFormula,frame,advance]
  | cons c cs ih =>
    change scan guess (frame emitLiteral c ++ emitFormula cs) (.literals k false) = _
    rw [show scan guess (frame emitLiteral c ++ emitFormula cs) (.literals k false) =
      scan guess (emitFormula cs) (scan guess (frame emitLiteral c) (.literals k false)) by
        exact List.foldl_append ..,clause,ih]
    cases ok : c.eval (fun _ => guess) <;> simp [ok,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem scan_serialized (F : Formula d) (guess : Bool) :
    scan guess (HistoryCNF.serialize F) = .done (violations F (fun _ => guess)) := by
  unfold HistoryCNF.serialize
  rw [formulaScan]
  congr 1
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have relabel : (c.relabel Fin.val).eval (fun _ => guess)=c.eval (fun _ => guess) := by
      simp [Std.Sat.CNF.Clause.relabel,Std.Sat.CNF.Clause.eval,Function.comp_def]
    cases ok : c.eval (fun _ => guess) <;>
      simpa [Std.Sat.CNF.relabel,violations,relabel,ok] using ih

theorem verifies_cut (F : Formula d) (guess : Bool) :
    score guess (HistoryCNF.serialize F) = some (IsingImprovement.weight F (candidate F (fun _ => guess))) := by
  rw [score,scan_serialized,candidate_weight]

def counter : Cursor → ℕ
  | .clauses k | .literals k _ | .sign k _ | .digits k _ | .digit k _ | .done k => k
  | .invalid => 0

theorem advance_counter (g b : Bool) (s : Cursor) : counter (advance g s b) ≤ counter s + 1 := by
  cases s <;> cases b <;> simp only [advance,counter] <;> (first | omega | split_ifs <;> omega)

theorem scan_counter (g : Bool) (w : Word) (s : Cursor) : counter (scan g w s) ≤ counter s+w.length := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons b bs ih =>
    have next := advance_counter g b s
    have rem := ih (advance g s b)
    change counter (scan g bs (advance g s b)) ≤ counter s + (bs.length+1)
    omega

/-- Every bit triggers one transition. The counter fits in one more than
the binary logarithm of the input length, including the empty input. -/
def counted (g : Bool) : Word → Cursor → Cursor×ℕ
  | [],s => (s,0)
  | b::bs,s => let r := counted g bs (advance g s b); (r.1,r.2+1)

theorem counted_run (g : Bool) (w : Word) (s : Cursor) :
    counted g w s = (scan g w s,w.length) := by
  induction w generalizing s with | nil => rfl | cons b bs ih => simp only [counted,ih]; rfl

theorem counter_width (g : Bool) (w : Word) :
    counter (scan g w) < 2^(w.length.log2+1) := by
  have bound := scan_counter g w (.clauses 0)
  simp only [counter,zero_add] at bound
  exact bound.trans_lt Nat.lt_log2_self

end PhysicalPnp.EqualityChainCut
