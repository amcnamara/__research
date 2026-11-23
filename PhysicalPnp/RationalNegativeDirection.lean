import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Decide whether a finite symmetric rational quadratic form has a negative
direction, and return a rational vector realizing it. The zero-pivot case
also handles indefinite matrices with vanishing diagonal. -/

namespace PhysicalPnp.RationalNegativeDirection

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℚ

def Symmetric (A : Mat n) : Prop := ∀ i j, A i j = A j i

def quad (A : Mat n) (v : Vec n) : ℚ := ∑ i, ∑ j, v i * A i j * v j

def tail (A : Mat (n+1)) : Mat n := fun i j => A i.succ j.succ

def cross (A : Mat (n+1)) (v : Vec n) : ℚ := ∑ j, A 0 j.succ * v j

def schur (A : Mat (n+1)) : Mat n :=
  fun i j => A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0

/-- Store a stage of elimination before reading its coefficients again. -/
def table (A : Mat n) : Mat n :=
  let rows := Vector.ofFn fun i => Vector.ofFn (A i)
  fun i j => (rows[i])[j]

@[simp] theorem table_eq (A : Mat n) : table A = A := by funext i j; simp [table]

theorem tail_symmetric (A : Mat (n+1)) (h : Symmetric A) : Symmetric (tail A) :=
  fun i j => h i.succ j.succ

theorem schur_symmetric (A : Mat (n+1)) (h : Symmetric A) : Symmetric (schur A) := by
  intro i j
  simp only [schur,h i.succ j.succ,mul_comm (A 0 i.succ) (A 0 j.succ)]

theorem split_quad (A : Mat (n+1)) (h : Symmetric A) (x : ℚ) (v : Vec n) :
    quad A (Fin.cons x v) = A 0 0*x^2 + 2*x*cross A v + quad (tail A) v := by
  simp only [quad,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib,tail,cross]
  have left : (∑ i, x * A 0 i.succ * v i) = x*(∑ i, A 0 i.succ*v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have right : (∑ i, v i*A i.succ 0*x) = x*(∑ i, A 0 i.succ*v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i.succ 0]
    ring
  rw [left,right]
  ring

theorem schur_quad (A : Mat (n+1)) (v : Vec n) :
    quad (schur A) v = quad (tail A) v - (cross A v)^2 / A 0 0 := by
  simp only [quad,schur,mul_sub,sub_mul,Finset.sum_sub_distrib,tail]
  congr 1
  simp only [cross,pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem complete_square (A : Mat (n+1)) (h : Symmetric A) (pivot : A 0 0≠0) (x : ℚ) (v : Vec n) :
    quad A (Fin.cons x v) = A 0 0 * (x+cross A v / A 0 0)^2 + quad (schur A) v := by
  rw [split_quad A h,schur_quad]
  field_simp
  ring

def basis (j : Fin n) : Vec n := fun i => if j=i then 1 else 0

theorem cross_basis (A : Mat (n+1)) (j : Fin n) : cross A (basis j)=A 0 j.succ := by
  simp [cross,basis,mul_ite]

theorem quad_basis (A : Mat n) (j : Fin n) : quad A (basis j)=A j j := by
  simp [quad,basis,ite_mul,mul_ite]

def coupling (A : Mat (n+1)) : Option (Fin n) :=
  (List.finRange n).find? fun j => A 0 j.succ≠0

theorem coupling_found (A : Mat (n+1)) (j : Fin n) (h : coupling A=some j) : A 0 j.succ≠0 := by
  simpa [coupling] using List.find?_some h

theorem coupling_absent (A : Mat (n+1)) (h : coupling A=none) : ∀ j : Fin n, A 0 j.succ=0 := by
  simpa [coupling,List.find?_eq_none] using h

def solve : (n : ℕ) → Mat n → Option (Vec n)
  | 0, _ => none
  | n+1, A =>
    if A 0 0 < 0 then some (basis 0)
    else if A 0 0 = 0 then
      match coupling A with
      | some j => some (Fin.cons ((-A j.succ j.succ-1)/(2*A 0 j.succ)) (basis j))
      | none => (solve n (table (tail A))).map (Fin.cons 0)
    else
      (solve n (table (schur A))).map fun v => Fin.cons (-cross A v / A 0 0) v

/-- The returned vector is negative. A negative vector exists only if the
procedure returns one. Both clauses are proved by the same elimination. -/
theorem specification (n : ℕ) (A : Mat n) (symm : Symmetric A) :
    match solve n A with
    | some v => quad A v<0
    | none => ∀ v, 0≤quad A v := by
  induction n with
  | zero => simp [solve,quad]
  | succ n ih =>
    by_cases negative : A 0 0 < 0
    · simp [solve,negative,quad_basis]
    · by_cases zero : A 0 0=0
      · simp only [solve,if_neg negative,if_pos zero]
        cases pick : coupling A with
        | some j =>
          have nonzero := coupling_found A j pick
          simp only [split_quad A symm,zero,zero_mul,zero_add,cross_basis,quad_basis,tail]
          have identity : 2*((-A j.succ j.succ-1)/(2*A 0 j.succ))*A 0 j.succ+A j.succ j.succ = -1 := by
            field_simp
            ring
          rw [identity]
          norm_num
        | none =>
          have vanishes (v : Vec n) : cross A v=0 := by simp [cross,coupling_absent A pick]
          simp only [table_eq]
          have sub := ih (tail A) (tail_symmetric A symm)
          cases found : solve n (tail A) with
          | some v => simpa [found,split_quad A symm,zero,vanishes] using sub
          | none =>
            simp only [found] at sub
            intro v
            rw [←Fin.cons_self_tail v,split_quad A symm,zero,vanishes]
            simpa using sub (Fin.tail v)
      · simp only [solve,if_neg negative,if_neg zero,table_eq]
        have nonzero := zero
        have pos : 0 < A 0 0 := lt_of_le_of_ne (le_of_not_gt negative) (Ne.symm nonzero)
        have sub := ih (schur A) (schur_symmetric A symm)
        cases found : solve n (schur A) with
        | some v =>
          simp only [found] at sub
          simpa [complete_square A symm nonzero,neg_div] using sub
        | none =>
          simp only [found] at sub
          intro v
          rw [←Fin.cons_self_tail v,complete_square A symm nonzero]
          exact add_nonneg (mul_nonneg pos.le (sq_nonneg _)) (sub _)

theorem returns (A : Mat n) (symm : Symmetric A) (v : Vec n) (found : solve n A=some v) :
    quad A v<0 := by simpa [found] using specification n A symm

theorem exact (A : Mat n) (symm : Symmetric A) :
    (∃ v,solve n A=some v) ↔ ∃ v,quad A v<0 := by
  refine ⟨fun ⟨v,h⟩ => ⟨v,returns A symm v h⟩,?_⟩
  rintro ⟨v,hv⟩
  cases h : solve n A with
  | some u => exact ⟨u,rfl⟩
  | none =>
    have nonneg : ∀ u,0≤quad A u := by simpa [h] using specification n A symm
    exact (not_lt_of_ge (nonneg v) hv).elim

end PhysicalPnp.RationalNegativeDirection
