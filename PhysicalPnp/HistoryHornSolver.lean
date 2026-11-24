import PhysicalPnp.HistoryHornBranches
import Mathlib.Data.Fintype.Card

/-! An executable least-model search for each Horn branch. A failed clause
can force only one new positive name. Starting with all names false gives
at most n insertions and one final scan on n occurring variables. -/
namespace PhysicalPnp.HistoryWriter.Horn

open Std.Sat

def positives (c : CNF.Clause α) := (c.filter (·.2)).map Prod.fst

private theorem positive_names (c : CNF.Clause α) (i : α) : i ∈ positives c ↔ (i,true) ∈ c := by
  simp [positives]

private theorem positive_length (c : CNF.Clause α) : (positives c).length = (c.map Prod.snd).count true := by
  induction c with
  | nil => rfl
  | cons lit c ih => rcases lit with ⟨v,_|_⟩ <;> simpa [positives] using ih

private def bits (s : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ s)

private theorem no_failure (F : CNF (Fin n)) (s : Finset (Fin n))
    (empty : F.find? (fun c => !c.eval (bits s)) = none) : F.eval (bits s) = true := by
  apply List.all_eq_true.mpr
  simpa using List.find?_eq_none.mp empty

/-- In a clause false at s but true in a model extending s, some new
positive variable must be set. All its negative literals stay false. -/
private theorem new_positive (c : CNF.Clause (Fin n)) (s m : Finset (Fin n)) (extends_ : s ⊆ m)
    (no : c.eval (bits s) = false) (yes : c.eval (bits m) = true) :
    ∃ i ∈ positives c, i ∉ s ∧ i ∈ m := by
  have failed (i : Fin n) (b : Bool) (mem : (i,b) ∈ c) : bits s i ≠ b := by
    simpa using List.any_eq_false.mp no (i,b) mem
  obtain ⟨i,mem⟩ : ∃ i, (i,bits m i) ∈ c := by
    simpa [CNF.Clause.eval,List.any_eq_true] using yes
  cases val : bits m i with
  | true =>
    rw [val] at mem
    exact ⟨i,(positive_names ..).mpr mem,by simpa [bits] using failed i true mem,of_decide_eq_true val⟩
  | false =>
    rw [val] at mem
    have inside : i ∈ s := by simpa [bits] using failed i false mem
    exact False.elim ((of_decide_eq_false val) (extends_ inside))

private theorem positive_single {c : CNF.Clause α} (short : (positives c).length ≤ 1) (hi : i ∈ positives c) :
    positives c = [i] := by
  cases l : positives c with
  | nil => simp_all
  | cons v vs =>
    cases vs with
    | nil =>
      obtain rfl : i=v := by simpa [l] using hi
      rfl
    | cons _ _ => simp [l] at short

/-- Count one scan each time the propagation procedure looks for a false
clause. A scan can stop at its first false clause. -/
def counted (F : CNF (Fin n)) : ℕ → Finset (Fin n) → Option (Finset (Fin n)) × ℕ
  | 0,_ => (none,0)
  | t+1,s =>
    match F.find? (fun c => !c.eval (bits s)) with
    | none => (some s,1)
    | some row =>
      match (positives row).head? with
      | none => (none,1)
      | some i =>
        let rest := counted F t (insert i s)
        (rest.1,rest.2+1)

def propagate (F : CNF (Fin n)) (t : ℕ) (s : Finset (Fin n)) := (counted F t s).1

private theorem step (F : CNF (Fin n)) (t : ℕ) (s : Finset (Fin n)) :
    propagate F (t+1) s = match F.find? (fun c => !c.eval (bits s)) with
      | none => some s
      | some c => match (positives c).head? with
        | none => none
        | some i => propagate F t (insert i s) := by
  unfold propagate
  rw [counted]
  cases F.find? (fun c => !c.eval (bits s)) with
  | none => rfl
  | some c => dsimp only; cases (positives c).head? <;> rfl

theorem scan_bound (F : CNF (Fin n)) (t : ℕ) (s : Finset (Fin n)) : (counted F t s).2 ≤ t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [counted]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (ih _)

private theorem sound (F : CNF (Fin n)) (s out : Finset (Fin n)) (t : ℕ)
    (run : propagate F t s = some out) : F.eval (bits out) = true := by
  induction t generalizing s with
  | zero => contradiction
  | succ t ih =>
    rw [step] at run
    cases hit : F.find? (fun c => !c.eval (bits s)) with
    | none => simp only [hit,Option.some.injEq] at run; exact run ▸ no_failure F s hit
    | some c =>
      rw [hit] at run
      cases head : (positives c).head? with
      | none => simp [head] at run
      | some i => exact ih (insert i s) (by simpa only [head] using run)

private theorem complete (F : CNF (Fin n)) (horn : exceptions F = 0) (s model : Finset (Fin n))
    (sat : F.eval (bits model) = true) (sub : s ⊆ model) (t : ℕ) (room : n < s.card+t) :
    ∃ out, propagate F t s = some out := by
  induction t generalizing s with
  | zero =>
    have cap : s.card ≤ n := by simpa using Finset.card_le_univ s
    omega
  | succ t ih =>
    rw [step]
    cases found : F.find? (fun c => !c.eval (bits s)) with
    | none => exact ⟨_,rfl⟩
    | some c =>
      have member := List.mem_of_find?_eq_some found
      have bad : c.eval (bits s) = false := by simpa using List.find?_some found
      obtain ⟨i,positive,fresh,forced⟩ := new_positive c s model sub bad (List.all_eq_true.mp sat c member)
      have small : (positives c).length ≤ 1 := by
        rw [positive_length]
        simpa [exceptions] using List.countP_eq_zero.mp horn c member
      have one := positive_single small positive
      simp only [one,List.head?_cons]
      apply ih (insert i s) (Finset.insert_subset forced sub)
      rw [Finset.card_insert_of_not_mem fresh]
      omega

def solveHorn (F : CNF (Fin n)) := propagate F (n+1) ∅

theorem solveHorn_correct (F : CNF (Fin n)) (horn : exceptions F = 0) :
    (solveHorn F).isSome ↔ ∃ a, F.eval a = true := by
  constructor
  · intro hit
    obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨bits out,sound F ∅ out (n+1) ok⟩
  · rintro ⟨a,yes⟩
    let m := Finset.univ.filter (fun i : Fin n => a i = true)
    have rep : bits m = a := by funext i; simp [m,bits]
    have sat : F.eval (bits m) = true := rep ▸ yes
    exact Option.isSome_iff_exists.mpr (complete F horn ∅ m sat (Finset.empty_subset _) (n+1) (by simp))

def decideSAT (F : CNF (Fin n)) : Bool := (branches F).any (fun G => (solveHorn G).isSome)

theorem decision (F : CNF (Fin n)) : decideSAT F = true ↔ ∃ a, F.eval a = true := by
  rw [decideSAT,List.any_eq_true]
  constructor
  · rintro ⟨G,mem,solved⟩
    obtain ⟨a,good⟩ := (solveHorn_correct G (branches_horn _ _ mem)).mp solved
    exact ⟨a,(branches_eval a F).mp ⟨G,mem,good⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨G,mem,h⟩ := (branches_eval a F).mpr model
    exact ⟨G,mem,(solveHorn_correct G (branches_horn _ _ mem)).mpr ⟨a,h⟩⟩

end PhysicalPnp.HistoryWriter.Horn
