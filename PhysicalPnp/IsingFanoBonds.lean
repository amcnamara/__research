import PhysicalPnp.IsingFanoVisibility

/-! A simple complete graph realizes the separating Fano score with one signed unit
bond per unordered pair of spins, with no fields, loops, or parallel bonds. -/
namespace PhysicalPnp.IsingFanoBonds

open IsingFano (Reading coeff gram)
open IsingFanoCharges (number)
open IsingFanoVisibility (inner table)
open IsingPatchNetwork (Increasing Ordered orient)
open QuadraticPhase (sign)
open IsingParityWitness (moment)

abbrev Pair := Increasing 28

def coupling (i j : Fin 28) : ℤ := inner (number.symm i) (number.symm j)

def negative (e : Pair) := decide (coupling e.val.1 e.val.2 < 0)

def cost (neg a b : Bool) := HotChain.mismatch a (if neg then !b else b)

def energy (x : Fin 28 → Bool) : ℕ := ∑ e : Pair,cost (negative e) (x e.val.1) (x e.val.2)

noncomputable def matrix (v : ℝ) (i j : Fin 28) := table v (number.symm i) (number.symm j)

noncomputable def prediction (M : Fin 28 → Fin 28 → ℝ) :=
  ∑ e : Pair,(1-(sign (negative e):ℝ)*M e.val.1 e.val.2)/2

def spinTable (x : Fin 28 → Bool) (i j : Fin 28) : ℤ := sign (x i)*sign (x j)

theorem bond_count : Fintype.card Pair=378 := by decide +kernel

theorem coupling_symm (i j : Fin 28) : coupling i j=coupling j i := by simp [coupling,IsingFanoVisibility.inner,mul_comm]

theorem coupling_diag (i : Fin 28) : coupling i i=3 := by
  have h := IsingFano.scaled (number.symm i) (number.symm i)
  rw [IsingFano.diagonal,mul_one] at h
  exact_mod_cast h.symm

private theorem two_signs : ∀ i j : Reading,i≠j → inner i j=1 ∨ inner i j= -1 := by decide +kernel

theorem coupling_sign (e : Pair) : coupling e.val.1 e.val.2=sign (negative e) := by
  have h := two_signs _ _ (number.symm.injective.ne e.property.ne)
  change coupling e.val.1 e.val.2=1 ∨ coupling e.val.1 e.val.2= -1 at h
  rcases h with h|h <;> simp [negative,h,sign]

theorem matrix_symm (v : ℝ) (i j : Fin 28) : matrix v i j=matrix v j i := by
  simp [matrix,table,IsingFanoVisibility.inner,mul_comm,eq_comm]

theorem matrix_diag (v : ℝ) (i : Fin 28) : matrix v i i=1 := by simp [matrix,table]

theorem matrix_relabel (v : ℝ) (i j : Reading) : matrix v (number i) (number j)=table v i j := by
  simp [matrix]

theorem cost_sign (neg a b : Bool) :
    (cost neg a b : ℝ)=(1-(sign neg:ℝ)*((sign a:ℝ)*(sign b:ℝ)))/2 := by
  cases neg <;> cases a <;> cases b <;> norm_num [cost,HotChain.mismatch,sign]

theorem prediction_actual (x : Fin 28 → Bool) :
    prediction (fun i j => (spinTable x i j:ℝ))=(energy x:ℝ) := by
  simp only [prediction,energy,Nat.cast_sum,cost_sign,spinTable,Int.cast_mul]

private def splitPairs (n : ℕ) : Fin n ⊕ Ordered n ≃ Fin n × Fin n where
  toFun
    | .inl i => (i,i)
    | .inr e => e.val
  invFun p := if h : p.1=p.2 then .inl p.1 else .inr ⟨p,h⟩
  left_inv := by rintro (i|⟨⟨i,j⟩,h⟩) <;> simp [*]
  right_inv := by rintro ⟨i,j⟩; by_cases h : i=j <;> simp [h]

private theorem split_sum {R : Type*} [CommSemiring R] (f : Fin n → Fin n → R) (sym : ∀ i j,f i j=f j i) :
    (∑ i,∑ j,f i j) = (∑ i,f i i)+∑ e : Increasing n,2*f e.val.1 e.val.2 := by
  let g (p : Fin n × Fin n) := f p.1 p.2
  have diag := (splitPairs n).sum_comp g
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at diag
  have ordered := (orient n).sum_comp (fun p => f p.val.1 p.val.2)
  rw [Fintype.sum_prod_type] at ordered
  have row (e : Increasing n) : (∑ b : Bool,f (orient n (e,b)).val.1 (orient n (e,b)).val.2) =
      2*f e.val.1 e.val.2 := by
    rw [Fintype.sum_bool]
    change f e.val.2 e.val.1 + f e.val.1 e.val.2 = 2*f e.val.1 e.val.2
    rw [sym e.val.2 e.val.1,two_mul]
  simp only [row] at ordered
  exact diag.symm.trans (congrArg ((∑ i,f i i)+·) ordered.symm)

private theorem score_entries (M : Reading→Reading→ℝ) :
    IsingFanoAlignment.score M=∑ i,∑ j,(inner i j:ℝ)*M i j := by
  simp only [IsingFanoAlignment.score,IsingParityWitness.form,IsingFanoVisibility.inner,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem score_relabel (M : Fin 28 → Fin 28 → ℝ) :
    IsingFanoAlignment.score (fun i j => M (number i) (number j)) = ∑ i,∑ j,(coupling i j:ℝ)*M i j := by
  rw [score_entries,← number.sum_comp (fun i => ∑ j,(coupling i j:ℝ)*M i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← number.sum_comp (fun j => (coupling (number i) j:ℝ)*M (number i) j)]
  simp [coupling]

/-- The diagonal contributes 84 and each unordered off-diagonal bond occurs twice. -/
theorem score_identity (M : Fin 28 → Fin 28 → ℝ) (sym : ∀ i j,M i j=M j i) (diag : ∀ i,M i i=1) :
    IsingFanoAlignment.score (fun i j => M (number i) (number j))=840-4*prediction M := by
  let f (i j : Fin 28) := (coupling i j:ℝ)*M i j
  have fs (i j) : f i j=f j i := by dsimp [f]; rw [coupling_symm i j,sym i j]
  have add (e : Pair) :
      2*f e.val.1 e.val.2+4*((1-(sign (negative e):ℝ)*M e.val.1 e.val.2)/2)=2 := by
    dsimp [f]; rw [coupling_sign]; ring
  have total := Finset.sum_congr (rfl : (Finset.univ : Finset Pair)=Finset.univ) (fun e _ => add e)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,bond_count,
    nsmul_eq_mul] at total
  rw [score_relabel,split_sum f fs]
  have base : (∑ i,f i i)=84 := by norm_num [f,coupling_diag,diag]
  rw [base]
  unfold prediction
  rw [← Finset.mul_sum]
  linarith

theorem prediction_visible (v : ℝ) : prediction (matrix v)=189-63*v := by
  have eq := score_identity (matrix v) (matrix_symm v) (matrix_diag v)
  simp only [matrix_relabel,IsingFanoVisibility.score_table] at eq
  linarith

theorem prediction_full : prediction (matrix 1)=126 := by rw [prediction_visible]; norm_num

theorem score_energy (x : Fin 28 → Bool) : IsingFanoAlignment.score
    (fun i j => (spinTable x (number i) (number j):ℝ))=840-4*(energy x:ℝ) := by
  rw [← prediction_actual x]
  apply score_identity (fun i j => (spinTable x i j:ℝ))
  · intro i j; simp [spinTable,mul_comm]
  · intro i; cases h : x i <;> norm_num [spinTable,h,sign]

theorem minimum (x : Fin 28 → Bool) : 135≤energy x := by
  let a (_ : Unit) (i : Reading) := x (number i)
  have upper := IsingFanoAlignment.law_bound (fun _ : Unit => (1:ℝ)) a (by simp) (by simp)
  have eq : moment (fun _ : Unit => (1:ℝ)) a = fun i j => (spinTable x (number i) (number j):ℝ) := by
    funext i j; simp [moment,a,spinTable]
  rw [eq,score_energy] at upper
  exact_mod_cast (by linarith : (135:ℝ)≤energy x)

def roundedState (r : Reading) (i : Fin 28) := IsingFanoVisibility.rounded r (number.symm i)
def ground := roundedState (0,0)

theorem ground_attained : energy ground=135 := by decide +kernel

end PhysicalPnp.IsingFanoBonds
