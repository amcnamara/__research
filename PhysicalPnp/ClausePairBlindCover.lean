import PhysicalPnp.ClausePairBlindCoverBody
import PhysicalPnp.ClausePairBlindPin

/-! Turn a mixed binary/ternary formula into ordinary proper ternary clauses
using six additional sites and six fixed clauses. Every original model has
one choice for the flag and all 32 choices for the auxiliary bits. -/
namespace PhysicalPnp.ClausePairBlindCover

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ParsimoniousCNF (Models)
open ClauseLocalBlocks (scope)
open ClausePairBlindPin (pin pin_eval)

def cover (F : Formula n) : Formula (n+6) := F.map grow ++ pin.relabel (gadget n)

theorem cover_eval (F : Formula n) (x : Fin (n+6)→Bool) :
    (cover F).eval x = (F.eval (x∘data) && !(x (flag n))) := by
  rw [cover,CNF.eval_append,CNF.eval_relabel,pin_eval]
  change (CNF.eval x (F.map grow) && !(x (flag n)))=_
  cases bit : x (flag n) with
  | false => simp [body_at_false F x bit]
  | true => simp

theorem cover_zero (F : Formula n) :
    (cover F).eval (fun _=>false)=F.eval (fun _=>false) := by simp [cover_eval,Function.comp_def]

theorem cover_sat (F : Formula n) :
    (∃u,(cover F).eval u=true) ↔ ∃x,F.eval x=true := by
  constructor
  · rintro ⟨u,h⟩
    rw [cover_eval,Bool.and_eq_true] at h
    exact ⟨_,h.1⟩
  · rintro ⟨x,h⟩
    exact ⟨combine x (fun _=>false),by
      rw [cover_eval,combine_data,h]
      change (true && !((combine x (fun _=>false)∘gadget n) 0))=true
      rw [combine_gadget]; rfl⟩

theorem proper_scopes (F : Formula n)
    (shape : (F.map scope).Nodup ∧ ∀c∈F,(c.map Prod.fst).Nodup ∧ (c.length=2 ∨ c.length=3)) :
    ClausePairBlindPin.Shape (cover F) := mounted_proper F pin shape.1 shape.2 ClausePairBlindPin.pin_shape

theorem clause_count (F : Formula n) : (cover F).length=F.length+6 := by
  simp [cover,CNF.relabel,ClausePairBlindPin.pin_length]

theorem literal_count (F : Formula n)
    (shape : (F.map scope).Nodup ∧ ∀c∈F,(c.map Prod.fst).Nodup ∧ (c.length=2 ∨ c.length=3)) :
    ((cover F).map List.length).sum=3*(F.length+6) := by
  have lens : (cover F).map List.length=(cover F).map (fun _=>3) :=
    List.map_congr_left fun c hc=>((proper_scopes F shape).2 c hc).2
  rw [lens,List.map_const',List.sum_replicate_nat,clause_count,Nat.mul_comm]

private theorem models_iff (F : Formula n) (x : Fin (n+6)→Bool) :
    (cover F).eval x=true ↔ F.eval (x∘data)=true ∧ pin.eval (x∘gadget n)=true := by
  rw [cover_eval,Bool.and_eq_true,pin_eval]
  rfl

def splitModels (F : Formula n) : Models (cover F) ≃ Models F × Models pin where
  toFun u := ⟨⟨u.val∘data,((models_iff F _).mp u.prop).1⟩,
    ⟨u.val∘gadget n,((models_iff F _).mp u.prop).2⟩⟩
  invFun pair := ⟨combine pair.1.val pair.2.val,(models_iff F _).mpr (by
    simpa only [combine_data,combine_gadget] using And.intro pair.1.prop pair.2.prop)⟩
  left_inv u := Subtype.ext (combine_restrict u.val)
  right_inv u := Prod.ext (Subtype.ext (combine_data u.1.val u.2.val)) (Subtype.ext (combine_gadget u.1.val u.2.val))

def modelEquiv (F : Formula n) : Models (cover F) ≃ Models F × (Fin 5→Bool) :=
  (splitModels F).trans ((Equiv.refl _).prodCongr ClausePairBlindPin.pinModels)

theorem model_data (F : Formula n) (u : Models (cover F)) : (modelEquiv F u).1.val=u.val∘data := rfl

theorem model_count (F : Formula n) : Fintype.card (Models (cover F))=32*Fintype.card (Models F) := by
  rw [Fintype.card_congr (modelEquiv F),Fintype.card_prod,Fintype.card_fun]
  simp [Nat.mul_comm]

def extensionEquiv (F : Formula n) (x : Models F) :
    {u : Models (cover F) // u.val∘data=x.val} ≃ (Fin 5→Bool) where
  toFun u := (modelEquiv F u.val).2
  invFun z := ⟨(modelEquiv F).symm (x,z),by
    rw [←model_data F,Equiv.apply_symm_apply]⟩
  left_inv u := by
    apply Subtype.ext
    apply (modelEquiv F).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (Subtype.ext u.prop.symm) rfl
  right_inv z := congrArg Prod.snd ((modelEquiv F).apply_symm_apply (x,z))

theorem extensions (F : Formula n) (x : Models F) :
    Fintype.card {u : Models (cover F) // u.val∘data=x.val}=32 := by
  rw [Fintype.card_congr (extensionEquiv F x),Fintype.card_fun]; decide

end PhysicalPnp.ClausePairBlindCover
