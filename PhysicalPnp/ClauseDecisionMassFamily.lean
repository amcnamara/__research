import PhysicalPnp.ClauseDecisionMass
import PhysicalPnp.ClauseSpectralCompleteness
import PhysicalPnp.FoldedSATEvaluatorCertificate

/-! A matched wrapper of arbitrary input clauses. A control bit is pinned
twice. At the compatible pins the pivot's true branch accepts every old
assignment and its false branch computes the entire input formula. All
opposite-polarity resolvents contain both signs of the control. -/

namespace PhysicalPnp.ClauseDecisionMass.Family

open Std.Sat
open RobustWitness (Formula)
open ClauseSpectralCompleteness (modelCount count_pos)
open private guards_true from PhysicalPnp.RobustWitnessField

def control (n : ℕ) : Fin (n+2) := 0
def pivot (n : ℕ) : Fin (n+2) := (0 : Fin (n+1)).succ
def data (i : Fin n) : Fin (n+2) := i.succ.succ

def tail (b : Bool) (c : CNF.Clause (Fin n)) : CNF.Clause (Fin (n+2)) :=
  (control n,b)::c.relabel data

def bank (b : Bool) (F : Formula n) : Formula (n+2) :=
  F.map (fun c=>(pivot n,b)::tail b c)

def pins (n : ℕ) (yes : Bool) : Formula (n+2) :=
  [[(control n,false)],[(control n,!yes)]]

def formula (F : Formula n) (yes : Bool) : Formula (n+2) :=
  pins n yes ++ bank true F ++ bank false F ++ RobustWitness.guards (n+2)

def setting (t z : Bool) (x : Fin n→Bool) : Fin (n+2)→Bool := Fin.cons t (Fin.cons z x)

theorem bank_value (b : Bool) (F : Formula n) (u : Fin (n+2)→Bool) :
    (bank b F).eval u=((u (pivot n)==b) || (u (control n)==b) || F.eval (u∘data)) := by
  induction F with
  | nil => simp [bank]
  | cons c cs ih =>
    change (CNF.Clause.eval u ((pivot n,b)::tail b c) && (bank b cs).eval u)=_
    rw [ih]
    simp only [tail,CNF.Clause.eval_cons,CNF.Clause.eval_relabel,CNF.eval_cons]
    cases u (pivot n)==b <;> cases u (control n)==b <;> simp

theorem value (F : Formula n) (yes t z : Bool) (x : Fin n→Bool) :
    (formula F yes).eval (setting t z x)=(yes && !t && (z || F.eval x)) := by
  have xeq : setting t z x ∘ data=x:=funext (by intro i;simp [setting,data,Function.comp_def])
  simp only [formula,CNF.eval_append,bank_value,xeq,guards_true,Bool.and_true]
  cases t <;> cases z <;> cases yes <;> simp [pins,setting,pivot,control,CNF.Clause.eval]

theorem verdict (F : Formula n) (yes : Bool) :
    (∃u,(formula F yes).eval u=true) ↔ yes=true := by
  constructor
  · rintro ⟨u,hit⟩
    have split : setting (u 0) (Fin.tail u 0) (Fin.tail (Fin.tail u))=u:=by simp [setting]
    rw [←split,value] at hit
    aesop
  · rintro rfl
    exact ⟨setting false true (fun _=>false),by simp [value]⟩

private theorem count_sum (F : Formula n) : modelCount F=∑x : Fin n→Bool,(F.eval x).toNat := by
  rw [modelCount,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases F.eval x <;> rfl

private theorem split_sum (f : (Fin (n+1)→Bool)→ℕ) : (∑x,f x) =
    (∑ xs : Fin n→Bool,f (Fin.cons true xs))+(∑ xs : Fin n→Bool,f (Fin.cons false xs)) := by
  rw [←(Fin.consEquiv (fun _ : Fin (n+1)=>Bool)).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem count (F : Formula n) (yes : Bool) :
    modelCount (formula F yes)=if yes then 2^n+modelCount F else 0 := by
  rw [count_sum,split_sum]
  rw [split_sum (fun xs : Fin (n+1)→Bool=>((formula F yes).eval (Fin.cons true xs)).toNat),
    split_sum (fun xs : Fin (n+1)→Bool=>((formula F yes).eval (Fin.cons false xs)).toNat)]
  have consValue (t z : Bool) (x : Fin n→Bool) :
      (formula F yes).eval (Fin.cons t (Fin.cons z x))=(yes && !t && (z || F.eval x)):=value F yes t z x
  simp only [consValue]
  cases yes <;> simp [count_sum]

theorem magnitude_threshold (F : Formula n) :
    2^n<modelCount (formula F true) ↔ ∃x,F.eval x=true := by
  rw [count,if_pos rfl,←count_pos]
  omega

end PhysicalPnp.ClauseDecisionMass.Family
