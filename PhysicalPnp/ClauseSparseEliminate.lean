import PhysicalPnp.LocalCNF
import Mathlib.Tactic

/-! Davis–Putnam elimination with at most one resolvent. A pure variable
can discharge an arbitrary number of clauses. A mixed variable with one
clause of each polarity yields their disjunction after erasing the pivot.
This is a bounded form of variable elimination in Davis and Putnam,
*A Computing Procedure for Quantification Theory* (1960),
https://doi.org/10.1145/321033.321034. -/
namespace PhysicalPnp.ClauseSparseEliminate

open Std.Sat (CNF)
variable {α : Type*} [DecidableEq α]

def strip (u : α) (c : CNF.Clause α) : CNF.Clause α := c.filter (fun l => decide (l.1 ≠ u))

theorem clause_update (u : α) (b : Bool) (c : CNF.Clause α) (x : α → Bool) :
    c.eval (Function.update x u b) = (c.contains (u,b) || (strip u c).eval x) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    obtain ⟨k,s⟩ := l
    by_cases eq : k=u
    · subst k
      cases b <;> cases s <;>
        simp [strip, CNF.Clause.eval_cons, ih, List.contains_cons, Bool.or_assoc] at *
    · simp [strip, CNF.Clause.eval_cons, ih, List.contains_cons, beq_iff_eq, eq, Ne.symm eq,
        Function.update_of_ne eq, Bool.or_left_comm, Bool.or_comm, Bool.or_assoc] at *

structure Bins (α : Type*) where
  kept : CNF α
  positive : CNF α
  negative : CNF α

def empty : Bins α := ⟨[],[],[]⟩

/-- Clauses containing both polarities are satisfied at either pivot value. -/
def insert (u : α) (c : CNF.Clause α) (m : Bins α) : Bins α :=
  match c.contains (u,true), c.contains (u,false) with
  | true,true => m
  | true,false => {m with positive := strip u c :: m.positive}
  | false,true => {m with negative := strip u c :: m.negative}
  | false,false => {m with kept := strip u c :: m.kept}

def bins (u : α) (F : CNF α) : Bins α := F.foldr (insert u) empty

theorem bins_eval (F : CNF α) (u : α) (b : Bool) (x : α → Bool) :
    F.eval (Function.update x u b) = ((bins u F).kept.eval x &&
      (if b then (bins u F).negative.eval x else (bins u F).positive.eval x)) := by
  induction F with
  | nil => cases b <;> rfl
  | cons c F ih =>
    change (c.eval (Function.update x u b) && CNF.eval (Function.update x u b) F) = _
    rw [clause_update, ih]
    change _ = ((insert u c (bins u F)).kept.eval x &&
      (if b then (insert u c (bins u F)).negative.eval x else (insert u c (bins u F)).positive.eval x))
    cases hp : c.contains (u,true) <;> cases hn : c.contains (u,false) <;> cases b <;>
      simp at hp hn <;> simp [insert, hp, hn, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

def resolve (kept : CNF α) : CNF α → CNF α → Option (CNF α)
  | [],_ | _,[] => some kept
  | [p],[n] => some ((p++n)::kept)
  | _,_ => none

structure Move (α : Type*) where
  residual : CNF α
  positive : CNF α

def step (F : CNF α) (u : α) : Option (Move α) :=
  let m := bins u F
  (resolve m.kept m.positive m.negative).map (fun out => ⟨out,m.positive⟩)

omit [DecidableEq α] in
theorem resolve_eval (cs ps ns out : CNF α) (ok : resolve cs ps ns = some out) (x : α→Bool) :
    out.eval x = (cs.eval x && (ps.eval x || ns.eval x)) := by
  cases ps with
  | nil => simp [resolve] at ok; subst out; simp
  | cons p ps =>
    cases ns with
    | nil => simp [resolve] at ok; subst out; simp
    | cons n ns =>
      cases ps <;> cases ns <;> simp [resolve] at ok
      subst out
      simp [CNF.Clause.eval, List.any_append, Bool.and_comm]

theorem expanded {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m) :
    resolve (bins u F).kept (bins u F).positive (bins u F).negative = some m.residual ∧
      m.positive = (bins u F).positive := by
  cases h : resolve (bins u F).kept (bins u F).positive (bins u F).negative with
  | none => simp [step,h] at hit
  | some out => simp [step,h] at hit; subst m; exact ⟨rfl,rfl⟩

def restoreBit (u : α) (m : Move α) (x : α→Bool) : α→Bool :=
  Function.update x u (!(m.positive.eval x))

theorem restore_eval {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m) (x : α→Bool) :
    F.eval (restoreBit u m x) = m.residual.eval x := by
  obtain ⟨spec,positive⟩ := expanded hit
  rw [restoreBit, bins_eval, positive, resolve_eval _ _ _ _ spec]
  cases p : (bins u F).positive.eval x <;> simp

theorem existential {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m) (x : α→Bool) :
    m.residual.eval x = true ↔ ∃ b, F.eval (Function.update x u b) = true := by
  constructor
  · intro h
    exact ⟨!(m.positive.eval x), (restore_eval hit x).trans h⟩
  · rintro ⟨b,h⟩
    have spec := (expanded hit).1
    rw [resolve_eval _ _ _ _ spec]
    rw [bins_eval] at h
    cases b <;> simp_all

theorem project {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m)
    (x : α→Bool) (model : F.eval x=true) : m.residual.eval x=true :=
  (existential hit x).mpr ⟨x u,by simpa only [Function.update_eq_self] using model⟩

theorem equisat {F : CNF α} {u : α} {m : Move α} (hit : step F u=some m) :
    (∃ x, F.eval x=true) ↔ ∃ x, m.residual.eval x=true := by
  constructor
  · rintro ⟨x,model⟩; exact ⟨x,project hit x model⟩
  · rintro ⟨x,model⟩; exact ⟨restoreBit u m x, (restore_eval hit x).trans model⟩

end PhysicalPnp.ClauseSparseEliminate
