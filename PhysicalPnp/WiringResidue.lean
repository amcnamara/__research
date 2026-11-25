import PhysicalPnp.SharingCircle
import PhysicalPnp.SerializedCNFSize
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! Independent replicas of the two six-junction exact-one wirings from
the final boundary experiment. Every physical junction is compiled to
its positive row and three pairwise exclusions before binary serialization. -/
namespace PhysicalPnp.WiringResidue

open Std.Sat
open SharingCircle (Triple)
abbrev Wiring (V : Type) := List (Triple V)
abbrev Bits (V : Type) := V→Bool

def base : Bool→Wiring (Fin 7)
  | true=>[⟨0,2,4⟩,⟨0,2,5⟩,⟨0,2,6⟩,⟨1,3,4⟩,⟨1,3,5⟩,⟨1,3,6⟩]
  | false=>[⟨0,1,2⟩,⟨0,2,6⟩,⟨0,3,4⟩,⟨1,2,3⟩,⟨1,3,5⟩,⟨4,5,6⟩]

def formula (W : Wiring V) : CNF V := W.flatMap Triple.rows
abbrev Model (W : Wiring V) := {x : Bits V // (formula W).eval x=true}
abbrev models [Fintype V] [DecidableEq V] (W : Wiring V) := Fintype.card (Model W)
def hits [DecidableEq V] (W : Wiring V) (v : V) := (W.flatMap Triple.sites).count v

theorem checks (W : Wiring V) (x : Bits V) :
    (formula W).eval x=true ↔ ∀t∈W,t.Holds x := by
  change (W.flatMap Triple.rows).all (CNF.Clause.eval x)=true ↔ _
  simp only [List.all_flatMap,List.all_eq_true]
  exact forall₂_congr (fun t _=>by simpa [CNF.eval,List.all_eq_true] using t.checked x)

theorem local_degrees (b : Bool) : (List.finRange 7).map (hits (base b))=[3,3,3,3,2,2,2] := by
  cases b <;> decide

theorem local_uses (b : Bool) (i : Fin 7) : hits (base b) i=if i.val<4 then 3 else 2 := by
  cases b <;> fin_cases i <;> decide

set_option maxRecDepth 8192 in
theorem local_count (b : Bool) : models (base b)=if b then 5 else 0 := by
  rw [models,Fintype.card_subtype]
  cases b <;> decide +kernel

set_option maxRecDepth 8192 in
theorem one_marked : Fintype.card {a : Model (base true) // a.val 4=true}=1 := by
  decide +kernel

def move (f : V→T) (t : Triple V) : Triple T := ⟨f t.a,f t.b,f t.c⟩
@[simp] theorem move_holds (f : V→T) (t : Triple V) (x : Bits T) :
    (move f t).Holds x ↔ t.Holds (x ∘ f) := Iff.rfl

def copies (k : ℕ) (b : Bool) : Wiring (Fin k×Fin 7) :=
  (List.finRange k).flatMap (fun i=>(base b).map (move (Prod.mk i)))

theorem copies_check (k : ℕ) (b : Bool) (x : Bits (Fin k×Fin 7)) :
    (formula (copies k b)).eval x=true ↔ ∀i : Fin k,(formula (base b)).eval (fun j=>x (i,j))=true := by
  simp only [checks,copies,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  constructor
  · intro h i t ht
    exact h _ ⟨i,t,ht,rfl⟩
  · rintro h _ ⟨i,t,ht,rfl⟩
    exact h i t ht

def copyEquiv (k : ℕ) (b : Bool) : Model (copies k b) ≃ (Fin k→Model (base b)) where
  toFun x i:=⟨fun j=>x.val (i,j),(copies_check k b x.val).mp x.property i⟩
  invFun u:=⟨fun ij=>(u ij.1).val ij.2,(copies_check ..).mpr (fun i=>(u i).property)⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem copies_count (k : ℕ) (b : Bool) : models (copies k b)=(if b then 5 else 0)^k := by
  rw [models,Fintype.card_congr (copyEquiv k b),Fintype.card_fun,Fintype.card_fin]
  exact congrArg (·^k) (local_count b)

def numbered (W : Wiring (Fin k×Fin d)) : CNF (Fin (k*d)) := (formula W).relabel finProdFinEquiv
def emit (W : Wiring (Fin k×Fin d)) : Word := HistoryCNF.serialize (numbered W)
def word (k : ℕ) (b : Bool) : Word := emit (copies k b)

def numberEquiv (W : Wiring (Fin k×Fin d)) :
    {a : Fin (k*d)→Bool // (numbered W).eval a=true} ≃ Model W where
  toFun a:=⟨a.val ∘ finProdFinEquiv,by simpa only [numbered,CNF.eval_relabel] using a.property⟩
  invFun a:=⟨a.val ∘ finProdFinEquiv.symm,by
    rw [numbered,CNF.eval_relabel,show (a.val ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv=a.val from
      funext fun i=>congrArg a.val (finProdFinEquiv.symm_apply_apply i)]
    exact a.property⟩
  left_inv a:=Subtype.ext (funext fun i=>congrArg a.val (finProdFinEquiv.apply_symm_apply i))
  right_inv a:=Subtype.ext (funext fun i=>congrArg a.val (finProdFinEquiv.symm_apply_apply i))

theorem emit_iff (W : Wiring (Fin k×Fin d)) : HistoryCNF.BinarySAT (emit W) ↔ 0<models W := by
  rw [emit,HistoryCNF.serialize_sat_iff,models,←Fintype.card_congr (numberEquiv W),Fintype.card_pos_iff]
  exact ⟨fun ⟨a,h⟩=>⟨a,h⟩,fun ⟨a,h⟩=>⟨a,h⟩⟩

theorem word_iff (k : ℕ) (b : Bool) : HistoryCNF.BinarySAT (word k b) ↔ k=0 ∨ b=true := by
  rw [word,emit_iff,copies_count]
  cases k <;> cases b <;> simp

end PhysicalPnp.WiringResidue
