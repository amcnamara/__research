import PhysicalPnp.ClauseLocalBlocks

/-! A false flag with five completely free auxiliaries. Switching the flag
on activates two implication chains with opposite requirements on the same
bit. Every individual clause has three distinct names and its own scope. -/
namespace PhysicalPnp.ClausePairBlindPin
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (scope)
open ParsimoniousCNF (Models)

def Shape [DecidableEq α] (F : CNF α) :=
  (F.map scope).Nodup ∧ ∀c∈F,(c.map Prod.fst).Nodup ∧ c.length=3

/-- With flag 0 on, a true at 1 implies 2, then 3, then a false at 1. -/
def left : Formula 6 :=
  [[(1,false),(2,true),(0,false)],[(2,false),(3,true),(0,false)],[(3,false),(1,false),(0,false)]]

/-- With flag 0 on, a false at 1 implies 4, then 5, then a true at 1. -/
def right : Formula 6 :=
  [[(1,true),(4,true),(0,false)],[(4,false),(5,true),(0,false)],[(5,false),(1,true),(0,false)]]

def pin : Formula 6 := left++right

theorem left_active (x : Fin 6→Bool) (flag : x 0=true) :
    left.eval x=true ↔ x 1=false ∧ (x 2=true → x 3=true) := by
  cases y : x 1 <;> cases a : x 2 <;> cases b : x 3 <;>
    simp [left,CNF.eval,CNF.Clause.eval,flag,y,a,b]

theorem right_active (x : Fin 6→Bool) (flag : x 0=true) :
    right.eval x=true ↔ x 1=true ∧ (x 4=true → x 5=true) := by
  cases y : x 1 <;> cases c : x 4 <;> cases d : x 5 <;>
    simp [right,CNF.eval,CNF.Clause.eval,flag,y,c,d]

theorem pin_eval (x : Fin 6→Bool) : pin.eval x=!(x 0) := by
  apply Bool.eq_iff_iff.mpr
  cases h : x 0 with
  | false => simp [pin,left,right,CNF.eval,CNF.Clause.eval,h]
  | true =>
    simp only [pin,CNF.eval_append,Bool.and_eq_true,left_active x h,right_active x h]
    cases x 1 <;> simp

theorem pin_false : pin.eval (fun _=>false)=true := pin_eval _

theorem pin_length : pin.length=6 := rfl

theorem pin_shape : (pin.map scope).Nodup ∧ ∀c∈pin,(c.map Prod.fst).Nodup ∧ c.length=3 := by
  decide

/-- The satisfying assignments are in constructive bijection with all
choices of the five auxiliary bits. -/
def pinModels : Models pin ≃ (Fin 5→Bool) where
  toFun a := Fin.tail a.val
  invFun z := ⟨Fin.cons false z,by rw [pin_eval]; rfl⟩
  left_inv a := by
    apply Subtype.ext
    have h : a.val 0=false := by simpa [pin_eval] using a.property
    change Fin.cons false (Fin.tail a.val)=a.val
    rw [←h,Fin.cons_self_tail]
  right_inv z := Fin.tail_cons (α:=fun _ : Fin 6=>Bool) false z

theorem pin_count : Fintype.card (Models pin)=32 := by
  rw [Fintype.card_congr pinModels,Fintype.card_fun]
  decide

end PhysicalPnp.ClausePairBlindPin
