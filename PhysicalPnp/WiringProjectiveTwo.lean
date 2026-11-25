import PhysicalPnp.WiringProjective
import PhysicalPnp.WiringNinePhase
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! In dimension two, every finite system of ternary resolutions of the
identity has a Boolean readout. The proof uses only idempotence and holds
over any characteristic-zero field. It compares complementary matrices in
a finite directory of the supplied values. -/
namespace PhysicalPnp.WiringProjective.Two
open SharingCircle (Order Triple)

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K
variable {K : Type*} [Field K] [CharZero K]

def tr (A : Mat K) := A 0 0+A 1 1

omit [CharZero K] in
/-- The trace of a nonscalar two-dimensional idempotent is one. -/
theorem shape (A : Mat K) (h : A*A=A) : A=0 ∨ tr A=1 ∨ A=1 := by
  by_cases one : tr A=1
  · exact Or.inr (Or.inl one)
  have eqn (i j : Fin 2) : A i 0*A 0 j+A i 1*A 1 j=A i j := by
    simpa only [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun B:Mat K=>B i j) h
  have nz : tr A-1≠0 := sub_ne_zero.mpr one
  have off (i j : Fin 2) (e : (tr A-1)*A i j=0) : A i j=0 := (mul_eq_zero.mp e).resolve_left nz
  have b : A 0 1=0 := off 0 1 (by unfold tr;linear_combination eqn 0 1)
  have c : A 1 0=0 := off 1 0 (by unfold tr;linear_combination eqn 1 0)
  have bit (x : K) (ex : x*x=x) : x=0 ∨ x=1 := by
    have s : x*(x-1)=0 := by rw [mul_sub,ex,mul_one,sub_self]
    exact (mul_eq_zero.mp s).imp_right sub_eq_zero.mp
  have a := bit (A 0 0) (by simpa only [b,zero_mul,add_zero] using eqn 0 0)
  have d := bit (A 1 1) (by simpa only [c,zero_mul,zero_add] using eqn 1 1)
  rcases a with a|a <;> rcases d with d|d
  · left;ext i j;fin_cases i <;> fin_cases j <;> simp [a,b,c,d]
  · exact (one (by simp [tr,a,d])).elim
  · exact (one (by simp [tr,a,d])).elim
  · right;right;ext i j;fin_cases i <;> fin_cases j <;> simp [a,b,c,d,Matrix.one_apply]

theorem one_zero (A B C : Mat K) (ha : A*A=A) (hb : B*B=B) (hc : C*C=C) (row : A+B+C=1) :
    A=0 ∨ B=0 ∨ C=0 := by
  by_contra! no
  have trNZ (P : Mat K) (idem : P*P=P) (nz : P≠0) : tr P=1 ∨ tr P=2 := by
    rcases (shape P idem).resolve_left nz with e|rfl
    · exact Or.inl e
    · right;norm_num [tr]
  have sum : tr A+tr B+tr C=2 := by
    have v := congrArg tr row
    simp only [tr,Matrix.add_apply,Matrix.one_apply_eq] at v ⊢
    linear_combination v
  rcases trNZ A ha no.1 with a|a <;> rcases trNZ B hb no.2.1 with b|b <;>
    rcases trNZ C hc no.2.2 with c|c <;> norm_num [a,b,c] at sum

section Readout
variable {A : Type*} [Ring A] [Nontrivial A] [DecidableEq A]

/-- Compare the positions of a complementary pair only after handling
the two scalar outcomes. Exact matrix equality suffices. -/
def read (palette : List A) (x : A) : Bool :=
  if x=0 then false else if x=1 then true else decide (palette.idxOf x<palette.idxOf (1-x))

omit [Nontrivial A] in
@[simp] theorem read_zero (ps : List A) : read ps 0=false := by simp [read]
@[simp] theorem read_one (ps : List A) : read ps 1=true := by simp [read]

theorem pair (ps : List A) (x y : A) (hx : x*x=x) (ex : x∈ps) (ey : y∈ps) (total : x+y=1) :
    (read ps x).toNat+(read ps y).toNat=1 := by
  have cx : 1-x=y := by rw [←total];abel
  have cy : 1-y=x := by rw [←total];abel
  by_cases zero : x=0
  · have y1 : y=1 := by simpa only [zero,zero_add] using total
    simp [zero,y1]
  by_cases one : x=1
  · have zy : y=0 := by simpa only [one,sub_self] using cx.symm
    simp [one,zy]
  have yz : y≠0 := fun h=>one (by simpa [h] using total)
  have yo : y≠1 := fun h=>zero (by simpa [h] using cy.symm)
  have ne : x≠y := by
    intro same
    have double : x+x=1 := by simpa only [←same] using total
    have s := congrArg (fun t:A=>x*t) double
    have eq : x+x=x := by simpa only [mul_add,hx,mul_one] using s
    exact zero (add_left_cancel (show x+x=x+0 by simpa using eq))
  have diff := mt (List.idxOf_inj ex ey).mp ne
  rcases lt_or_gt_of_ne diff with l|g
  · simp [read,zero,one,yz,yo,cx,cy,l,Nat.not_lt_of_ge l.le]
  · simp [read,zero,one,yz,yo,cx,cy,g,Nat.not_lt_of_ge g.le]

end Readout

theorem color [DecidableEq (Mat K)] (palette : List (Mat K)) (A B C : Mat K) (memA : A∈palette) (memB : B∈palette)
    (memC : C∈palette) (ha : A*A=A) (hb : B*B=B) (hc : C*C=C) (row : A+B+C=1) :
    (read palette A).toNat+(read palette B).toNat+(read palette C).toNat=1 := by
  rcases one_zero A B C ha hb hc row with rfl|rfl|rfl
  · simpa using pair palette B C hb memB memC (by simpa using row)
  · simpa using pair palette A C ha memA memC (by simpa using row)
  · simpa using pair palette A B ha memA memB (by simpa using row)

/-- The same Boolean readout handles every context of a mounted ring. -/
theorem recovered (e p : Order n) (X : Fin n→Mat K) (idem : ∀i,X i*X i=X i)
    (rows : WiringNinePhase.Affine (Mat K) e p X) : ∃x,SharingCircle.Reduced e p x := by
  classical
  let palette := (List.finRange n).map X
  have member (i : Fin n) : X i∈palette := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  refine ⟨fun i=>read palette (X i),?_⟩
  intro i
  exact color palette _ _ _ (member i) (member (e i)) (member (p i)) (idem _) (idem _) (idem _) (rows i)

end PhysicalPnp.WiringProjective.Two
