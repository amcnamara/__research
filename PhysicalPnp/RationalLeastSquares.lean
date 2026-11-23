import PhysicalPnp.RationalNegativeDirection
import Mathlib.Data.Fin.Rev

/-! Exact quadratic minimization with rational coefficients and a prescribed
constant term. Reversing the coefficient order keeps that term until the last
stage of symmetric elimination. Positive semidefiniteness allows singular
pivots and nonunique minimizers. -/

namespace PhysicalPnp.RationalLeastSquares

open RationalNegativeDirection (Vec Mat quad Symmetric tail cross schur table split_quad complete_square)

def PSD (A : Mat n) : Prop := ∀ v,0≤quad A v

theorem diagonal (A : Mat n) (pos : PSD A) (i : Fin n) : 0≤A i i := by
  simpa only [RationalNegativeDirection.quad_basis] using pos (RationalNegativeDirection.basis i)

/-- A zero pivot has zero coupling to every tail vector. A nonzero
coupling would let the first entry force the total quadratic form to −1. -/
theorem zero_cross (A : Mat (n+1)) (sym : Symmetric A) (pos : PSD A) (zero : A 0 0=0) (v : Vec n) :
    cross A v=0 := by
  by_contra ne
  let t := (-quad (tail A) v-1)/(2*cross A v)
  have value : 2*t*cross A v = -quad (tail A) v-1 := by
    dsimp [t]
    field_simp
    ring
  have impossible := pos (Fin.cons t v)
  rw [split_quad A sym,zero,zero_mul,zero_add,value] at impossible
  linarith only [impossible]

theorem zero_row (A : Mat (n+1)) (sym : Symmetric A) (pos : PSD A) (zero : A 0 0=0) (j : Fin n) :
    A 0 j.succ=0 := by
  simpa only [RationalNegativeDirection.cross_basis] using zero_cross A sym pos zero (RationalNegativeDirection.basis j)

def reduced (A : Mat (n+1)) : Mat n := if A 0 0=0 then tail A else schur A

def lift (A : Mat (n+1)) (v : Vec n) : Vec (n+1) :=
  Fin.cons (if A 0 0=0 then 0 else -(cross A v/A 0 0)) v

theorem reduced_sym (A : Mat (n+1)) (s : Symmetric A) : Symmetric (reduced A) := by
  by_cases z : A 0 0=0
  · simpa only [reduced,if_pos z] using RationalNegativeDirection.tail_symmetric A s
  · simpa only [reduced,if_neg z] using RationalNegativeDirection.schur_symmetric A s

theorem lift_value (A : Mat (n+1)) (s : Symmetric A) (v : Vec n) : quad A (lift A v)=quad (reduced A) v := by
  by_cases z : A 0 0=0
  · simp [lift,reduced,z,split_quad A s]
  · simp [lift,reduced,z,complete_square A s z]

theorem reduced_pos (A : Mat (n+1)) (s : Symmetric A) (pos : PSD A) : PSD (reduced A) := by
  intro v
  rw [←lift_value A s v]
  exact pos _

theorem lower (A : Mat (n+1)) (s : Symmetric A) (pos : PSD A) (t : ℚ) (v : Vec n) :
    quad (reduced A) v≤quad A (Fin.cons t v) := by
  by_cases z : A 0 0=0
  · simp [reduced,z,split_quad A s,zero_cross A s pos z]
  · rw [reduced,if_neg z,complete_square A s z]
    exact le_add_of_nonneg_left (mul_nonneg (diagonal A pos 0) (sq_nonneg _))

/-- Cache the back-substituted vector; subsequent coordinates do not
rerun its earlier reconstruction. -/
private def store (v : Vec n) : Vec n :=
  let data := Vector.ofFn v
  fun i => data[i]

@[simp] private theorem store_eq (v : Vec n) : store v=v := by funext i; simp [store]

/-- Every intermediate matrix and reconstructed vector is materialized.
With the last coordinate fixed to one, each leading coordinate is free. -/
def lastMin : (d : ℕ) → Mat (d+1) → Vec (d+1)
  | 0,_ => fun _ => 1
  | d+1,A =>
    let v := lastMin d (table (reduced A))
    store (lift A v)

theorem last_one (d : ℕ) (A : Mat (d+1)) : lastMin d A (Fin.last d)=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change lastMin (d+1) A (Fin.last d).succ=1
    simpa only [lastMin,store_eq,lift,Fin.cons_succ] using ih (table (reduced A))

theorem last_optimal (d : ℕ) (A : Mat (d+1)) (s : Symmetric A) (pos : PSD A) (v : Vec (d+1))
    (fixed : v (Fin.last d)=1) : quad A (lastMin d A)≤quad A v := by
  induction d with
  | zero =>
    have same : lastMin 0 A=v := by funext i; fin_cases i; exact fixed.symm
    rw [same]
  | succ d ih =>
    have tail_one : Fin.tail v (Fin.last d)=1 := fixed
    calc
      _ = quad (reduced A) (lastMin d (reduced A)) := by
        simp only [lastMin,store_eq,RationalNegativeDirection.table_eq,lift_value A s]
      _ ≤ quad (reduced A) (Fin.tail v) := ih _ (reduced_sym A s) (reduced_pos A s pos) _ tail_one
      _ ≤ quad A v := by simpa only [Fin.cons_self_tail] using lower A s pos (v 0) (Fin.tail v)

def flipVector (v : Vec n) : Vec n := fun i => v i.rev
def flipMatrix (A : Mat n) : Mat n := fun i j => A i.rev j.rev

@[simp] theorem flip_twice (v : Vec n) : flipVector (flipVector v)=v := by funext i; simp [flipVector]

theorem flip_value (A : Mat n) (v : Vec n) : quad (flipMatrix A) (flipVector v)=quad A v := by
  unfold quad flipMatrix flipVector
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,v i.rev*A i.rev j*v j := Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp Fin.revPerm (fun j => v i.rev*A i.rev j*v j)
    _ = _ := Equiv.sum_comp Fin.revPerm (fun i => ∑ j : Fin n,v i*A i j*v j)

theorem flip_left (A : Mat n) (v : Vec n) : quad (flipMatrix A) v=quad A (flipVector v) := by
  simpa only [flip_twice] using flip_value A (flipVector v)

def normalized (d : ℕ) (A : Mat (d+1)) : Vec (d+1) :=
  flipVector (lastMin d (table (flipMatrix A)))

theorem constant_term (d : ℕ) (A : Mat (d+1)) : normalized d A 0=1 := by
  simpa only [normalized,flipVector,Fin.rev_zero] using last_one d (table (flipMatrix A))

theorem optimal (d : ℕ) (A : Mat (d+1)) (sym : Symmetric A) (pos : PSD A) (v : Vec (d+1))
    (fixed : v 0=1) : quad A (normalized d A) ≤ quad A v := by
  have s : Symmetric (flipMatrix A) := fun i j => sym i.rev j.rev
  have h : PSD (flipMatrix A) := fun x => by rw [flip_left]; exact pos _
  have one : flipVector v (Fin.last d)=1 := by simpa only [flipVector,Fin.rev_last] using fixed
  simpa only [normalized,RationalNegativeDirection.table_eq,←flip_left A (lastMin d (flipMatrix A)),flip_value]
    using last_optimal d (flipMatrix A) s h (flipVector v) one

/-- A zero residual is decidable by evaluating the returned vector, even
when the matrix has a nontrivial kernel. -/
theorem zero_iff (d : ℕ) (A : Mat (d+1)) (sym : Symmetric A) (pos : PSD A) :
    quad A (normalized d A)=0 ↔ ∃ v : Vec (d+1),v 0=1 ∧ quad A v=0 := by
  constructor
  · exact fun h => ⟨_,constant_term d A,h⟩
  · rintro ⟨v,fixed,kernel⟩
    exact le_antisymm ((optimal d A sym pos v fixed).trans_eq kernel) (pos _)

/-- Both a zero pivot and a nonzero off-diagonal coupling occur in
the form (2x₀−x₁)² with a free third coordinate. -/
theorem singular_example :
    let A : Mat 3 := ![![4,-2,0],![-2,1,0],![0,0,0]]
    normalized 2 A=![1,2,0] ∧ quad A (normalized 2 A)=0 := by decide +kernel

theorem fractional_example :
    let A : Mat 2 := ![![3,1],![1,2]]
    normalized 1 A=![1,-1/2] ∧ quad A (normalized 1 A)=5/2 := by decide +kernel

end PhysicalPnp.RationalLeastSquares
