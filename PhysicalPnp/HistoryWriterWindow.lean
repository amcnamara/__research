import PhysicalPnp.HistoryWriterAccess
import PhysicalPnp.HistoryWriterTemplate
import Mathlib.Algebra.BigOperators.Fin

/-! One fixed native machine writes the entire output of any bounded-window
word map. The stored prefix has four possible marks per coordinate. Applied
to fixed history dimensions this gives a single exact canonical tableau
writer across all input lengths, with a constant native clock. -/

namespace PhysicalPnp.HistoryWriter.Window

open Access Schedule ConeLoader MachineReduction

abbrev Image (B : ℕ) := Fin B→Mark

def observe (x : Word) (i : Fin B) := layout x [] i.val

def decode : (B : ℕ) → Image B → Word
  | 0, _ => []
  | B+1, a => match a 0 with
    | .bit b => b :: decode B (a ∘ Fin.succ)
    | _ => []

theorem sees (B : ℕ) (x : Word) : decode B (observe x) = x.take B := by
  induction B generalizing x with
  | zero => rfl
  | succ B ih =>
    cases x with
    | nil => simp [decode,observe,layout]
    | cons b xs =>
      have hd : observe (b::xs) (0 : Fin (B+1))=.bit b := by simp [observe,layout]
      have tail : observe (B:=B+1) (b::xs) ∘ Fin.succ = observe (B:=B) xs := by
        funext i
        have a : ¬(i.val:ℤ)<0 := by omega
        have b : ¬(i.val:ℤ)+1<0 := by omega
        simp [Function.comp_def,observe,layout,Int.natCast_add,a,b]
      rw [decode,hd,tail,ih,List.take_succ_cons]

def collect (is_ : List (Fin B)) : List (Op (Image B)) :=
  is_.flatMap (fun i=>visit i.val (fun s m=>Function.update s i m) (fun _ _ out=>out))

private theorem collected (is_ : List (Fin B)) (raw out : ℤ→Mark) (s : Image B) :
    execute (collect is_) raw ⟨0,s,out⟩ =
      ⟨0,fun i=>if i∈is_ then raw i.val else s i,out⟩ := by
  induction is_ generalizing s with
  | nil => rfl
  | cons i is_ ih =>
    change execute (visit i.val _ _ ++ collect is_) _ _=_
    rw [execute_append,visited,Function.update_eq_self,ih]
    congr 1; funext j
    by_cases h : j∈is_ <;> by_cases e : j=i <;> simp_all [Function.update_apply]

def print (f : Image B→Word) (is_ : List ℕ) : List (Op (Image B)) :=
  is_.flatMap (fun i=>visit i (fun s _=>s) (fun s _ _=>layout (f s) [] i))

private theorem printed (f : Image B→Word) (is_ : List ℕ) (raw out : ℤ→Mark) (s : Image B) :
    execute (print f is_) raw ⟨0,s,out⟩ =
      ⟨0,s,fun j=>if 0≤j ∧ j.toNat∈is_ then layout (f s) [] j else out j⟩ := by
  induction is_ generalizing out with
  | nil => simp [print,execute]
  | cons i is_ ih =>
    change execute (visit i _ _ ++ print f is_) _ _=_
    rw [execute_append,visited,ih]
    congr 1; funext j
    by_cases hit : j=(i:ℤ)
    · subst j; simp
    · have neq : ¬(0≤j ∧ j.toNat=i) := by omega
      by_cases neg : 0≤j
      · have n : j.toNat ≠ i := by omega
        simp [Function.update_of_ne hit,neg,n]
      · simp [Function.update_of_ne hit,neg]

def code (B C : ℕ) (f : Image B→Word) : List (Op (Image B)) :=
  collect (List.finRange B) ++ print f (List.range (C+1))

def register (B : ℕ) : Image B ≃ Fin (4^B) :=
  (Equiv.arrowCongr (Equiv.refl _) markIndex).trans finFunctionFinEquiv

/-- Only the first B raw marks are read. A second sweep writes every possible
output position, including the delimiter. The finite table is fixed by B,C,f. -/
theorem writes (B C : ℕ) (f : Image B→Word) (bound : ∀ x : Word,(f (observe x)).length≤C) :
    Writes (fun x=>f (observe x)) := by
  let p := code B C f
  let s : Image B := fun _=>.blank
  refine ⟨machine (register B) p s,display (register B) p s,Polynomial.C (p.length+1),rfl,?_⟩
  intro x
  let raw := layout x []
  have eq : execute p raw (initial s) = ⟨0,observe x,layout (f (observe x)) []⟩ := by
    simp only [p,code,initial,execute_append,collected,List.mem_finRange,if_true,printed]
    congr 1; funext j
    change (if 0≤j ∧ j.toNat∈List.range (C+1) then layout (f (observe x)) [] j else .blank)=_
    by_cases range : 0≤j ∧ j.toNat∈List.range (C+1)
    · simp [range]
    · rw [if_neg range]
      by_cases neg : j<0
      · simp [layout,neg]
      · have far : (f (observe x)).length<j.toNat := by
          have h := bound x
          simp only [List.mem_range] at range
          omega
        have beyond : ((f (observe x)).map Mark.bit ++ [Mark.delimiter]).length≤j.toNat := by simp; omega
        simp [layout,neg,List.getElem?_eq_none beyond]
  have h := run (register B) p s x
  change execute p (layout x []) (initial s)=_ at eq
  rw [eq] at h
  exact ⟨p.length+1,by simp,true,h⟩

end PhysicalPnp.HistoryWriter.Window
