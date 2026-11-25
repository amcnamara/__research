import PhysicalPnp.ClauseDecisionMassErase

/-! Every clause of the arbitrary source contributes one row of each pivot
polarity. The shrinking one-resolvent test therefore declines this pivot
when the source has two or more clauses, although all candidate resolvents
are tautological. -/

namespace PhysicalPnp.ClauseDecisionMass

open Std.Sat
open ClauseSparseEliminate (bins)
variable {V : Type*} [DecidableEq V]

def exclusive (u : V) (b : Bool) (c : CNF.Clause V) :=
  c.contains (u,b) && !(c.contains (u,!b))

theorem pivot_degree (u : V) (b : Bool) (F : CNF V) :
    (if b then (bins u F).positive else (bins u F).negative).length = F.countP (exclusive u b) := by
  induction F with
  | nil => cases b <;> rfl
  | cons c cs ih =>
    rw [List.countP_cons]
    change (if b then (ClauseSparseEliminate.insert u c (bins u cs)).positive else
      (ClauseSparseEliminate.insert u c (bins u cs)).negative).length=_
    cases b <;> cases hp:c.contains (u,true) <;> cases hn:c.contains (u,false) <;>
      simp only [ClauseSparseEliminate.insert,hp,hn,exclusive,Bool.not_true,
        Bool.not_false,Bool.false_eq_true,Bool.true_and,Bool.false_and,ite_true,ite_false,List.length_cons] at ih ⊢ <;>
      simp [ih]

namespace Family

open RobustWitness (Formula)
open private separate noTail from PhysicalPnp.ClauseDecisionMassErase

private theorem bank_degree (b s : Bool) (F : Formula n) :
    (bank s F).countP (exclusive (pivot n) b) = if b=s then F.length else 0 := by
  have occurs (t : Bool) (c : CNF.Clause (Fin n)) :
      ((pivot n,s)::tail s c).contains (pivot n,t)=(t==s) := by
    apply Bool.eq_iff_iff.mpr
    simp [noTail s t c]
  induction F with
  | nil => simp [bank]
  | cons c cs ih =>
    change (((pivot n,s)::tail s c)::bank s cs).countP _=_
    rw [List.countP_cons,ih]
    cases b <;> cases s <;> simp [exclusive,occurs,noTail]

theorem degrees (F : Formula n) (tag : Bool) (b : Bool) :
    (if b then (bins (pivot n) (formula F tag)).positive
      else (bins (pivot n) (formula F tag)).negative).length=F.length := by
  rw [pivot_degree]
  have pins_zero : (pins n tag).countP (exclusive (pivot n) b) = 0 := by
    apply List.countP_eq_zero.mpr
    intro c mem
    simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> simp [exclusive,Ne.symm (separate n),List.contains_cons]
  have dir_zero : (RobustWitness.guards (n+2)).countP (exclusive (pivot n) b)=0 := by
    apply List.countP_eq_zero.mpr
    intro c mem
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
    by_cases h:i=pivot n <;> cases b <;> simp [exclusive,List.contains_cons,h,Ne.symm] at *
  simp only [formula,List.countP_append,pins_zero,dir_zero,bank_degree]
  cases b <;> simp

omit [DecidableEq V] in
private theorem declined (kept pos neg : CNF V) (hp : 2≤pos.length) (hn : 2≤neg.length) :
    ClauseSparseEliminate.resolve kept pos neg=none := by
  rcases pos with _|⟨p,_|⟨q,qs⟩⟩ <;> rcases neg with _|⟨s,_|⟨t,ts⟩⟩ <;>
    simp [ClauseSparseEliminate.resolve] at *

theorem sparse_declines (F : Formula n) (tag : Bool) (atLeast : 2≤F.length) :
    ClauseSparseEliminate.step (formula F tag) (pivot n)=none := by
  have p:=degrees F tag true
  have q:=degrees F tag false
  simp only [ite_false,ite_true,Bool.false_eq_true] at p q
  simp [ClauseSparseEliminate.step,declined _ _ _ (p ▸ atLeast) (q ▸ atLeast)]

end Family
end PhysicalPnp.ClauseDecisionMass
