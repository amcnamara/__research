import PhysicalPnp.WiringTripleRouting
import Mathlib.Tactic.Abel

/-! A signed solution of the input equations has a signed solution on every
routed row. The only additional levels used are zero and complements. -/
namespace PhysicalPnp.WiringTripleRouting
open SharingCircle (Triple)

def IntegerSolution {A : Type*} [Ring A] (F : List (Triple V)) (v : V→A) := ∀t∈F,v t.a+v t.b+v t.c=1

def integerAt {A : Type*} [Ring A] (F : List (Triple V)) (v : V→A) : Place F.length→A
  | .inr o => v (name F o)
  | .inl (o,_,t) => if t=0 then v (name F o) else if t=1 then 1-v (name F o) else 0

def integerLift {A : Type*} [Ring A] (F : List (Triple V)) (v : V→A) : Fin (30*F.length)→A :=
  integerAt F v ∘ (number F.length).symm

private theorem cycle_sum {A : Type*} [AddCommSemigroup A] (a : Color) (g : Color→A) :
    g (0-a)+g (1-a)+g (2-a)=g 0+g 1+g 2 := by
  fin_cases a
  · rfl
  · exact (show g 2+g 0+g 1=g 0+g 1+g 2 by ac_rfl)
  · exact (show g 1+g 2+g 0=g 0+g 1+g 2 by ac_rfl)

private theorem integer_row {A : Type*} [Ring A] [DecidableEq V] (F : List (Triple V)) (v : V→A)
    (hit : IntegerSolution F v) (s : Place F.length) :
    let q := next (name F)
    integerAt F v (column q 0 s)+integerAt F v (column q 1 s)+integerAt F v (column q 2 s)=1 := by
  dsimp only
  rcases s with ⟨o,a,k⟩|⟨i,r⟩
  · let q := next (name F)
    let g (t : Color) := integerAt F v (if t=0 then primary q o a k else aux o a t)
    change g (0-(a+k))+g (1-(a+k))+g (2-(a+k))=1
    rw [cycle_sum]
    have val : integerAt F v (primary q o a k)=v (name F o) := by
      fin_cases k <;> simp [primary,anchor,strand,integerAt,q]
    change integerAt F v (primary q o a k)+(1-v (name F o))+0=1
    rw [val]
    abel
  · let g (c : Color) := v (pick (F.get i) c)
    change g (0-r)+g (1-r)+g (2-r)=1
    rw [cycle_sum]
    exact hit _ (List.get_mem _ _)

theorem integerLift_rows {A : Type*} [Ring A] [DecidableEq V] (F : List (Triple V)) (v : V→A)
    (hit : IntegerSolution F v) (i : Fin (30*F.length)) :
    integerLift F v i+integerLift F v (rail F i)+integerLift F v (copy F i)=1 := by
  obtain ⟨s,rfl⟩ := ((column (next (name F)) 0).trans (number F.length)).surjective i
  simpa only [Equiv.trans_apply,rail,copy,compile_eq,endpoint_row,integerLift,Function.comp_apply,
    Equiv.symm_apply_apply] using integer_row F v hit s

theorem integerLift_bounds (F : List (Triple V)) (v : V→ℤ)
    (bounded : ∀j,(-1 : ℤ) ≤ v j ∧ v j ≤ 2) (i : Fin (30*F.length)) :
    (-1 : ℤ) ≤ integerLift F v i ∧ integerLift F v i ≤ 2 := by
  unfold integerLift Function.comp
  rcases (number F.length).symm i with ⟨o,a,t⟩|o
  · have h := bounded (name F o)
    fin_cases t <;> simp [integerAt] <;> omega
  · exact bounded _

end PhysicalPnp.WiringTripleRouting
