import PhysicalPnp.LocalReferenceSpin

/-! Two unit clauses flank a path of equality constraints on n+1 Boolean
variables. Changing only the last unit replaces one model by zero models. -/
namespace PhysicalPnp.WarmEqualityChain

open LocalReferenceSpin (Formula)
open Std.Sat

def link (i : Fin n) : Formula (n+1) :=
  [[(i.castSucc,false),(i.succ,true)],[(i.castSucc,true),(i.succ,false)]]

def formula (n : ℕ) (b : Bool) : Formula (n+1) :=
  [[(0,true)],[(Fin.last n,b)]] ++ LocalCNF.each (fun i : Fin n => link i)

theorem link_eval (i : Fin n) (a : Fin (n+1) → Bool) :
    (link i).eval a=true ↔ a i.castSucc = a i.succ := by
  cases h : a i.castSucc <;> cases j : a i.succ <;> simp [link,CNF.eval,CNF.Clause.eval,h,j]

theorem eval_iff (n : ℕ) (b : Bool) (a : Fin (n+1) → Bool) :
    (formula n b).eval a=true ↔ b=true ∧ a=fun _ => true := by
  have walk (start : a 0=true) (step : ∀ i : Fin n,a i.castSucc=a i.succ) (j : Fin (n+1)) : a j=true := by
    induction j using Fin.induction with
    | zero => exact start
    | succ j ih => exact (step j).symm.trans ih
  have h : (formula n b).eval a=true ↔ a 0=true ∧ a (Fin.last n)=b ∧ ∀i : Fin n,a i.castSucc=a i.succ := by
    rw [formula,CNF.eval_append,Bool.and_eq_true,LocalCNF.eval_each]
    simp [CNF.Clause.eval,link_eval,and_assoc]
  rw [h]
  constructor
  · rintro ⟨s,last,edges⟩
    exact ⟨last.symm.trans (walk s edges _),funext (walk s edges)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,fun _=>rfl⟩

theorem model_count (n : ℕ) (b : Bool) :
    Fintype.card (ParsimoniousCNF.Models (formula n b)) = if b then 1 else 0 := by
  rw [Fintype.card_subtype]
  cases b
  · simp [eval_iff]
  · have one : Finset.univ.filter (fun a => (formula n true).eval a=true) = {fun _ => true} := by
      ext a
      simp [eval_iff]
    rw [one]
    rfl

theorem shape (n : ℕ) (b c : Bool) : (formula n b).map List.length = (formula n c).map List.length := rfl

end PhysicalPnp.WarmEqualityChain
