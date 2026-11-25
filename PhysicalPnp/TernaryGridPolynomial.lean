import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Functional polynomials on the three-valued parameter grid. Every
monomial has exponents 0,1,2. The tensor product of a three-point inverse
interpolation formula recovers each coefficient from the grid values. -/
namespace PhysicalPnp.TernaryGridPolynomial

abbrev Scalar := ZMod 3
abbrev Key (d : ℕ) := Vector (Fin 3) d
abbrev Point (d : ℕ) := Fin d → Scalar
abbrev Table (d : ℕ) := List (Key d × Scalar)

def keyEquiv (d : ℕ) : (Fin d → Fin 3) ≃ Key d where
  toFun := Vector.ofFn
  invFun e := e.get
  left_inv f := by funext i; simp [Vector.get]
  right_inv e := by ext i hi; simp [Vector.get]

local instance : Fintype (Key d) := Fintype.ofEquiv _ (keyEquiv d)

def monomial (e : Key d) (x : Point d) := ∏ i, (x i)^(e.get i).val

/-- Values on 0,1,2 recover respectively the constant term, the linear
coefficient by a difference, and the quadratic coefficient by a sum. -/
def dual (e : Fin 3) (x : Scalar) : Scalar :=
  if e=0 then (if x=0 then 1 else 0) else if e=1 then -x else -1

private theorem one_axis : ∀ e k : Fin 3, (∑ x : Scalar, dual e x*x^k.val)=if e=k then 1 else 0 := by
  decide +kernel

def weight (e : Key d) (x : Point d) := ∏ i, dual (e.get i) (x i)

theorem orthogonal (e k : Key d) :
    (∑ x, weight e x * monomial k x) = if e=k then 1 else 0 := by
  simp only [weight,monomial,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : Fin d) (v : Scalar) => dual (e.get i) v * v^(k.get i).val)]
  simp_rw [one_axis]
  by_cases same : e=k
  · subst k; simp
  · have different : ∃i, e.get i ≠ k.get i := by
      by_contra! eq
      exact same (Vector.ext fun i hi => eq ⟨i,hi⟩)
    obtain ⟨i,hi⟩:=different
    rw [if_neg same,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

def sumWith (f : Key d → Scalar) : Table d → Scalar
  | [] => 0
  | (e,c)::tail => c*f e+sumWith f tail

def value (t : Table d) (x : Point d) := sumWith (fun e => monomial e x) t

def coeff (t : Table d) (e : Key d) := sumWith (fun k => if e=k then 1 else 0) t

theorem recover (t : Table d) (e : Key d) : ∑ x, weight e x * value t x = coeff t e := by
  induction t with
  | nil => simp [value,coeff,sumWith]
  | cons term tail ih =>
    obtain ⟨k,c⟩:=term
    have point (x) : weight e x * value ((k,c)::tail) x =
        c*(weight e x*monomial k x) + weight e x*value tail x := by unfold value; rw [sumWith]; ring
    simp_rw [point]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,orthogonal,ih]
    rfl

private theorem evaluated (t : Table d) (x : Point d) :
    value t x = ∑ e : Key d, coeff t e * monomial e x := by
  induction t with
  | nil => simp [value,coeff,sumWith]
  | cons term tail ih =>
    obtain ⟨k,c⟩:=term
    have split (e : Key d) : coeff ((k,c)::tail) e * monomial e x =
        (if e=k then c*monomial e x else 0) + coeff tail e*monomial e x := by
      by_cases same : e=k <;> simp [coeff,sumWith,same,add_mul]
    simp_rw [split]
    rw [Finset.sum_add_distrib,←ih]
    simp [value,sumWith]

private theorem absent (t : Table d) (e : Key d) (miss : ∀ u∈t, u.1≠e) : coeff t e=0 := by
  induction t with
  | nil => rfl
  | cons term tail ih =>
    have h := (miss term List.mem_cons_self).symm
    obtain ⟨k,c⟩:=term
    simpa [coeff,sumWith,h] using ih (fun u hu => miss u (List.mem_cons_of_mem _ hu))

/-- This checks only keys that actually occur in the table. Repeated or
zero-weight entries are allowed and can cancel. -/
def present (t : Table d) := t.any (fun term => decide (coeff t term.1≠0))

theorem present_iff (t : Table d) : present t=true ↔ ∃ x : Point d, value t x≠0 := by
  constructor
  · intro accepted
    obtain ⟨u,_,nonzero⟩:=List.any_eq_true.mp accepted
    have c : coeff t u.1≠0 := of_decide_eq_true nonzero
    by_contra! vanish
    exact c (by rw [←recover]; simp [vanish])
  · rintro ⟨x,h⟩
    by_contra! silent
    have zero (e : Key d) : coeff t e=0 := by
      by_contra bad
      have atKey : ∃u∈t,u.1=e := by
        by_contra! miss
        exact bad (absent t e miss)
      obtain ⟨u,hu,rfl⟩:=atKey
      have found : present t=true := List.any_eq_true.mpr ⟨u,hu,decide_eq_true bad⟩
      simp_all
    exact h (by rw [evaluated]; simp [zero])

end PhysicalPnp.TernaryGridPolynomial
