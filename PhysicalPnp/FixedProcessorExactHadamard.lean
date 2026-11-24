import PhysicalPnp.HistoryBoundaryQuarterCode

/-! Normalized Paley matrices of orders 12 and 20 and their tensor product of
order 240. Only the two small matrices are checked by kernel reduction.
The product's Gram matrix follows algebraically.

R. E. A. C. Paley, *On Orthogonal Matrices* (1933).
<https://doi.org/10.1002/sapm1933121311> -/
namespace PhysicalPnp.FixedProcessorExact

open scoped BigOperators

def sign (b : Bool) : ℤ := if b then -1 else 1

def corr {J : Type*} [Fintype J] (f g : J→Bool) : ℤ := ∑ j, sign (f j)*sign (g j)

/-- The bordering row and column are positive. A nonzero quadratic residue
in the core gives a positive sign, while zero or a nonresidue gives a negative sign. -/
def paley (p : ℕ) (residues : List ℕ) (i j : Fin (p+1)) : Bool :=
  if i.val=0 ∨ j.val=0 then false else !(residues.contains ((j.val+p-i.val)%p))

def h12 := paley 11 [1,3,4,5,9]
def h20 := paley 19 [1,4,5,6,7,9,11,16,17]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem h12_gram : ∀ i j : Fin 12, corr (h12 i) (h12 j) = if i=j then 12 else 0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem h20_gram : ∀ i j : Fin 20, corr (h20 i) (h20 j) = if i=j then 20 else 0 := by decide

private theorem sign_xor (a b : Bool) : sign (a ^^ b)=sign a*sign b := by cases a <;> cases b <;> rfl

def tensor {I J : Type*} (f : I→Bool) (g : J→Bool) (a : I×J) := f a.1 ^^ g a.2

theorem corr_tensor {I J : Type*} [Fintype I] [Fintype J] (f f' : I→Bool) (g g' : J→Bool) :
    corr (tensor f g) (tensor f' g')=corr f f'*corr g g' := by
  simp only [corr,tensor,Fintype.sum_prod_type,sign_xor]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

abbrev Pair := Fin 12 × Fin 20

def coordinate : Fin 240 ≃ Pair := (finProdFinEquiv (m:=12) (n:=20)).symm

def hadamard (i j : Fin 240) := tensor (h12 (coordinate i).1) (h20 (coordinate i).2) (coordinate j)

@[simp] theorem constant_column (i : Fin 240) : hadamard i 0 = false := by
  have zero : coordinate 0=(0,0) := by decide
  simp [hadamard,zero,tensor,h12,h20,paley]

theorem gram (i j : Fin 240) : corr (hadamard i) (hadamard j) = if i=j then 240 else 0 := by
  let a := coordinate i
  let b := coordinate j
  have changeVars : corr (hadamard i) (hadamard j)=corr (tensor (h12 a.1) (h20 a.2)) (tensor (h12 b.1) (h20 b.2)) :=
    Equiv.sum_comp coordinate (fun k=>sign (tensor (h12 a.1) (h20 a.2) k)*sign (tensor (h12 b.1) (h20 b.2) k))
  rw [changeVars,corr_tensor,h12_gram,h20_gram]
  have eq : i=j ↔ a.1=b.1 ∧ a.2=b.2 := ⟨fun h=>⟨congrArg Prod.fst (congrArg coordinate h),congrArg Prod.snd (congrArg coordinate h)⟩,
    fun h=>coordinate.injective (Prod.ext h.1 h.2)⟩
  by_cases left : a.1=b.1 <;> by_cases right : a.2=b.2 <;> norm_num [eq,left,right]

end PhysicalPnp.FixedProcessorExact
