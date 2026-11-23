import PhysicalPnp.ClauseOccurrenceCycleShape

/-! Make all clauses have exactly three literal positions before separating
their occurrences. One new variable is pinned true, also giving the empty
clause a false literal. Duplicate literal positions add no solutions. -/

namespace PhysicalPnp.ClauseOccurrencePadding

open LocalReferenceSpin (Formula)
open Std.Sat (CNF Literal)
open ClauseLocalAffine (Bits)

def sentinel (n : ℕ) (b : Bool) : CNF.Clause (Fin (n+1)) := List.replicate 3 (0,b)
private def shifted (a : Literal (Fin n)) : Literal (Fin (n+1)) := (a.1.succ,a.2)

def row : CNF.Clause (Fin n)→CNF.Clause (Fin (n+1))
  | [] => sentinel n false
  | [a] => [shifted a,shifted a,shifted a]
  | [a,b] => [shifted a,shifted b,shifted b]
  | a::b::c::_ => [shifted a,shifted b,shifted c]

def pad (F : Formula n) : Formula (n+1) := sentinel n true::F.map row

private theorem row_cases (c : CNF.Clause (Fin n)) : (row c).length=3 := by
  cases c with
  | nil => rfl
  | cons a t => cases t with
    | nil => rfl
    | cons b t => cases t <;> rfl

theorem three (F : Formula n) : ClauseOccurrenceCycle.ThreeSlots (pad F) := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl|inTail
  · rfl
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp inTail
    exact row_cases d

theorem row_read (c : CNF.Clause (Fin n)) (small : c.length≤3) (y : Bits (n+1)) (on : y 0=true) :
    (row c).eval y=c.eval (Fin.tail y) := by
  cases c with
  | nil => simp [row,sentinel,CNF.Clause.eval,on]
  | cons a t =>
    cases t with
    | nil => simp [row,shifted,CNF.Clause.eval,Fin.tail]
    | cons b t =>
      cases t with
      | nil => simp [row,shifted,CNF.Clause.eval,Fin.tail]
      | cons c t =>
        cases t with
        | nil => rfl
        | cons d t => simp at small

theorem read (F : Formula n) (small : ∀c∈F,c.length≤3) (y : Bits (n+1)) :
    (pad F).eval y=true ↔ y 0=true ∧ F.eval (Fin.tail y)=true := by
  change ((sentinel n true).eval y && CNF.eval y (F.map row))=true ↔ _
  have pin : (sentinel n true).eval y=y 0 := by simp [sentinel,CNF.Clause.eval]
  rw [Bool.and_eq_true,pin]
  apply and_congr_right
  intro on
  simp only [CNF.eval,List.all_map,List.all_eq_true,Function.comp_apply]
  exact forall_congr' fun c=>forall_congr' fun hc=>by rw [row_read c (small c hc) y on]

theorem model_iff (F : Formula n) (small : ∀c∈F,c.length≤3) :
    (∃y,(pad F).eval y=true) ↔ ∃x,F.eval x=true := by
  refine ⟨fun ⟨y,pass⟩=>⟨_,((read F small y).mp pass).2⟩,?_⟩
  rintro ⟨x,pass⟩
  exact ⟨Fin.cons true x,(read F small _).mpr ⟨rfl,by simpa using pass⟩⟩

theorem length (F : Formula n) : (pad F).length=F.length+1 := by simp [pad]

theorem zero_fails (F : Formula n) : (pad F).eval (fun _=>false)=false := rfl

end PhysicalPnp.ClauseOccurrencePadding
