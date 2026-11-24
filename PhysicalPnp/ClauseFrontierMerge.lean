import PhysicalPnp.ClausePairBlindRestriction
import Mathlib.Data.List.Dedup

/-! An explicit frontier denotes a disjunction of CNFs. Syntactic subsumption
can drop an alternative. Two incomparable alternatives can also be merged
exactly by retaining their common clauses and distributing the remaining
rows. The cap is tested before constructing any Cartesian product. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat

/-- An item that covers the new item can stand in for it. Otherwise the
new item replaces every existing item that it covers. -/
def insertBy (covers : β → β → Bool) (item : β) (xs : List β) : List β :=
  if xs.any (fun x => covers x item) then xs
  else item :: xs.filter (fun x => !covers item x)

def pruneBy (covers : β → β → Bool) : List β → List β
  | [] => []
  | x :: xs => insertBy covers x (pruneBy covers xs)

theorem insertBy_any (covers : β → β → Bool) (test : β → Bool)
    (sound : ∀ x y, covers x y = true → test y = true → test x = true) (x : β) (xs : List β) :
    (insertBy covers x xs).any test = (x :: xs).any test := by
  apply Bool.eq_iff_iff.mpr
  simp only [insertBy]
  split
  next already =>
    obtain ⟨y,mem,cov⟩ := List.any_eq_true.mp already
    simp only [List.any_cons,Bool.or_eq_true]
    exact ⟨Or.inr,fun h => h.elim (fun yes => List.any_eq_true.mpr ⟨y,mem,sound y x cov yes⟩) id⟩
  next =>
    simp only [List.any_cons,Bool.or_eq_true,List.any_eq_true,List.mem_filter,Bool.not_eq_true']
    constructor
    · rintro (hit | ⟨y,⟨mem,_⟩,hit⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨y,mem,hit⟩
    · rintro (hit | ⟨y,mem,hit⟩)
      · exact Or.inl hit
      · cases h : covers x y with
        | false => exact Or.inr ⟨y,⟨mem,h⟩,hit⟩
        | true => exact Or.inl (sound _ _ h hit)

theorem pruneBy_any (covers : β → β → Bool) (test : β → Bool)
    (sound : ∀ x y, covers x y = true → test y = true → test x = true) (xs : List β) :
    (pruneBy covers xs).any test = xs.any test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pruneBy,insertBy_any covers test sound,List.any_cons,ih]

variable [DecidableEq α]

/-- Literal-set inclusion is insensitive to row order and repetition. -/
def subrow (c d : CNF.Clause α) := c.all d.contains

theorem subrow_iff (c d : CNF.Clause α) : subrow c d = true ↔ c ⊆ d := by
  simp [subrow,List.subset_def]

theorem subrow_eval (c d : CNF.Clause α) (sub : subrow c d = true) (a : α → Bool)
    (hit : c.eval a = true) : d.eval a = true := by
  obtain ⟨l,mem,yes⟩ := List.any_eq_true.mp hit
  exact List.any_eq_true.mpr ⟨l,(subrow_iff _ _).mp sub mem,yes⟩

/-- Each obligation of the weaker branch follows from one row of the stronger branch. -/
def coversRows (weak strong : CNF α) : Bool :=
  weak.all fun c => strong.any fun d => subrow d c

theorem coversRows_eval (weak strong : CNF α) (a : α → Bool) (cover : coversRows weak strong = true)
    (hit : strong.eval a = true) : weak.eval a = true := by
  apply List.all_eq_true.mpr
  intro c mem
  obtain ⟨d,source,sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover c mem)
  exact subrow_eval _ _ sub a (List.all_eq_true.mp hit d source)

def taut (c : CNF.Clause α) : Bool := c.any fun l => c.contains (l.1,!l.2)

theorem taut_eval (c : CNF.Clause α) (h : taut c = true) (a : α → Bool) : c.eval a = true := by
  obtain ⟨⟨v,b⟩,mem,both⟩ := List.any_eq_true.mp h
  by_cases same : a v = b
  · exact List.any_eq_true.mpr ⟨(v,b),mem,by simpa using same⟩
  · refine List.any_eq_true.mpr ⟨(v,!b),List.contains_iff_mem.mp both,?_⟩
    cases h : a v <;> cases b <;> simp_all

def simplify (F : CNF α) : CNF α :=
  pruneBy subrow ((F.filter fun c => !taut c).map List.dedup)

theorem simplify_eval (F : CNF α) (a : α → Bool) : (simplify F).eval a = F.eval a := by
  have neg (xs : CNF α) : xs.any (fun c => !c.eval a) = !xs.eval a := by
    induction xs with
    | nil => rfl
    | cons c cs ih => simp [List.any_cons,ih]
  have sub (c d : CNF.Clause α) (h : subrow c d = true) (hd : (!d.eval a) = true) :
      (!c.eval a) = true := by
    cases hit : c.eval a with
    | false => rfl
    | true => simp [subrow_eval c d h a hit] at hd
  have dedup (c : CNF.Clause α) : CNF.Clause.eval a c.dedup = c.eval a := by
    apply Bool.eq_iff_iff.mpr
    simp [CNF.Clause.eval,List.any_eq_true]
  have keep : (F.filter fun c => !taut c).all (CNF.Clause.eval a) = F.eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval,List.all_eq_true,List.mem_filter,Bool.not_eq_true',and_imp]
    refine ⟨fun h c mem => ?_,fun h c mem _ => h c mem⟩
    cases t : taut c with
    | false => exact h c mem t
    | true => exact taut_eval c t a
  apply Bool.not_inj
  rw [←neg,simplify,pruneBy_any _ _ sub,neg]
  simp only [CNF.eval,List.all_map,Function.comp_def,dedup,keep]

def crossRows (A B : CNF α) : CNF α := A.flatMap fun c => B.map fun d => c ++ d

omit [DecidableEq α] in
theorem crossRows_eval (A B : CNF α) (a : α → Bool) :
    (crossRows A B).eval a = (A.eval a || B.eval a) := by
  have pair (c d : CNF.Clause α) : CNF.Clause.eval a (c ++ d) = (c.eval a || d.eval a) :=
    List.any_append
  by_cases left : A.eval a = true
  · simp [left]
    apply List.all_eq_true.mpr
    intro row mem
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm
    simp [pair,List.all_eq_true.mp left c hc]
  · have bad : ∃ c ∈ A, c.eval a = false := by
      simpa [CNF.eval,List.all_eq_true] using left
    obtain ⟨c,hc,miss⟩ := bad
    rw [Bool.eq_false_iff.mpr left,Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro allRows
      apply List.all_eq_true.mpr
      intro d hd
      have hit := List.all_eq_true.mp allRows (c++d)
        (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩)
      simpa [pair,miss] using hit
    · intro allB
      apply List.all_eq_true.mpr
      intro row mem
      obtain ⟨e,_,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      simp [pair,List.all_eq_true.mp allB d hd]

def onlyRows (A B : CNF α) : CNF α := A.filter fun c => !B.contains c
def commonRows (A B : CNF α) : CNF α := A.filter B.contains

theorem factored_eval (A B : CNF α) (a : α → Bool) :
    CNF.eval a (commonRows A B ++ crossRows (onlyRows A B) (onlyRows B A)) =
      (A.eval a || B.eval a) := by
  have factor (X Y : CNF α) :
      X.eval a = ((commonRows X Y).eval a && (onlyRows X Y).eval a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [commonRows,onlyRows,CNF.eval,List.all_eq_true,List.mem_filter,and_imp,
      Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true']
    refine ⟨fun h => ⟨fun c hc _ => h c hc,fun c hc _ => h c hc⟩,fun ⟨yes,no⟩ c hc => ?_⟩
    by_cases mem : c ∈ Y
    · exact yes c hc mem
    · exact no c hc (by simpa using mem)
  have comm : (commonRows B A).eval a = (commonRows A B).eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [commonRows,CNF.eval,List.all_eq_true,List.mem_filter,List.contains_iff_mem,and_imp]
    exact ⟨fun h c ha hb => h c hb ha,fun h c hb ha => h c ha hb⟩
  rw [CNF.eval_append,crossRows_eval,factor A B,factor B A,comm]
  cases (commonRows A B).eval a <;> simp

/-- A budget in candidate row pairs, followed by a budget in retained row
and literal records. Failure leaves the two inputs available to the caller. -/
def merge? (cap : ℕ) (A B : CNF α) : Option (CNF α) :=
  let L := onlyRows A B
  let R := onlyRows B A
  if L.length * R.length ≤ cap then
    let C := simplify (commonRows A B ++ crossRows L R)
    if LocalCNF.records C ≤ cap then some C else none
  else none

theorem merge_exact (cap : ℕ) (A B C : CNF α) (merged : merge? cap A B = some C) (a : α → Bool) :
    C.eval a = (A.eval a || B.eval a) := by
  simp only [merge?] at merged
  split at merged <;> try contradiction
  split at merged <;> try contradiction
  cases merged
  rw [simplify_eval,factored_eval]

theorem merge_size (cap : ℕ) (A B C : CNF α) (merged : merge? cap A B = some C) :
    (onlyRows A B).length * (onlyRows B A).length ≤ cap ∧ LocalCNF.records C ≤ cap := by
  simp only [merge?] at merged
  split at merged <;> try contradiction
  split at merged <;> try contradiction
  cases merged
  exact ⟨by assumption,by assumption⟩

end PhysicalPnp.ClauseFrontier
