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

noncomputable def bondPrediction (M : Fin 28 → Fin 28 → ℝ) (e : Pair) :=
  (1-(sign (negative e):ℝ)*M e.val.1 e.val.2)/2

noncomputable def prediction (M : Fin 28 → Fin 28 → ℝ) := ∑ e : Pair,bondPrediction M e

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

theorem negative_iff (e : Pair) :
    negative e=true ↔ gram (number.symm e.val.1) (number.symm e.val.2)<0 := by
  change decide (coupling e.val.1 e.val.2<0)=true ↔ _
  rw [decide_eq_true_eq]
  have eq : (coupling e.val.1 e.val.2:ℚ)=3*gram (number.symm e.val.1) (number.symm e.val.2) :=
    (IsingFano.scaled _ _).symm
  have cast : coupling e.val.1 e.val.2<0 ↔ (coupling e.val.1 e.val.2:ℚ)<0 := by exact_mod_cast Iff.rfl
  rw [cast,eq]
  constructor <;> intro h <;> linarith only [h]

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
  simp only [prediction,bondPrediction,energy,Nat.cast_sum,cost_sign,spinTable,Int.cast_mul]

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
  unfold prediction bondPrediction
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


theorem bondPrediction_visible (v : ℝ) (e : Pair) :
    bondPrediction (matrix v) e = (1-v/3)/2 := by
  have ne := number.symm.injective.ne e.property.ne
  simp only [bondPrediction,matrix,table,if_neg ne]
  change (1-(sign (negative e):ℝ)*(v*(coupling e.val.1 e.val.2:ℝ)/3))/2 = _
  rw [coupling_sign]
  cases h : negative e <;> simp [sign]; ring

/-- For any normalized sampling law the input moment determines the actual probability
that a given bond is violated. Hidden variables and correlations are unrestricted. -/
theorem bond_mean {S : Type*} [Fintype S] (p : S→ℝ) (read : S→Fin 28→Bool)
    (norm : ∑ s,p s=1) (e : Pair) :
    bondPrediction (moment p read) e = ∑ s,p s*(cost (negative e) (read s e.val.1) (read s e.val.2):ℝ) := by
  let a := e.val.1
  let b := e.val.2
  calc _ = ((∑ s,p s)-(sign (negative e):ℝ)*(∑ s,p s*(sign (read s a):ℝ)*(sign (read s b):ℝ)))/2 := by
         rw [norm]; rfl
       _ = ∑ s,(p s-(sign (negative e):ℝ)*(p s*(sign (read s a):ℝ)*(sign (read s b):ℝ)))/2 := by
         rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
       _ = _ := by
         apply Finset.sum_congr rfl
         intro s _
         rw [cost_sign]
         dsimp [a,b]
         ring

theorem expected_energy {S : Type*} [Fintype S] (p : S→ℝ) (read : S→Fin 28→Bool)
    (norm : ∑ s,p s=1) : prediction (moment p read) = ∑ s,p s*(energy (read s):ℝ) := by
  simp only [prediction,bond_mean p read norm,energy,Nat.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expected_minimum {S : Type*} [Fintype S] (p : S→ℝ) (read : S→Fin 28→Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) : 135≤prediction (moment p read) := by
  rw [expected_energy p read norm]
  calc (135:ℝ) = ∑ s,p s*135 := by rw [← Finset.sum_mul,norm,one_mul]
       _ ≤ _ := Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (by exact_mod_cast minimum (read s)) (pos s))

/-- At least one actual signed-bond violation probability exceeds its proposed
value by 1/42. The excess has a specified sign and pertains to one of the 378 bonds. -/
theorem penalty_witness {S : Type*} [Fintype S] (p : S→ℝ) (read : S→Fin 28→Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) :
    ∃ e : Pair,1/42 ≤ bondPrediction (moment p read) e-bondPrediction (matrix 1) e := by
  let d (e : Pair) := bondPrediction (moment p read) e-bondPrediction (matrix 1) e
  have ne : (Finset.univ : Finset Pair).Nonempty := ⟨⟨(0,1),by decide⟩,Finset.mem_univ _⟩
  obtain ⟨e,_,highest⟩ := Finset.exists_max_image Finset.univ d ne
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun j hj => highest j hj)
  have total : (∑ j,d j) = prediction (moment p read)-126 := by
    simp only [d,Finset.sum_sub_distrib]
    change prediction (moment p read)-prediction (matrix 1)=_
    rw [prediction_full]
  rw [total] at upper
  simp only [Finset.sum_const,Finset.card_univ,bond_count,nsmul_eq_mul] at upper
  norm_num1 at upper
  have lower := expected_minimum p read pos norm
  refine ⟨e,?_⟩
  change 1/42≤d e
  have bound := (sub_le_sub_right lower (126:ℝ)).trans upper
  calc (1/42:ℝ) = 9/378 := by norm_num
       _ ≤ d e := (div_le_iff₀ (by norm_num : (0:ℝ)<378)).2 (by rw [mul_comm]; norm_num1 at bound; exact bound)

theorem penalty_error (M N : Fin 28→Fin 28→ℝ) (e : Pair) :
    |bondPrediction M e-bondPrediction N e|=|M e.val.1 e.val.2-N e.val.1 e.val.2|/2 := by
  rw [show bondPrediction M e-bondPrediction N e =
      -(sign (negative e):ℝ)*(M e.val.1 e.val.2-N e.val.1 e.val.2)/2 by unfold bondPrediction; ring,
    abs_div,abs_mul,abs_neg]
  cases h : negative e <;> norm_num [sign]

theorem accuracy_witness {S : Type*} [Fintype S] (p : S→ℝ) (read : S→Fin 28→Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) :
    ∃ e : Pair,1/21≤|moment p read e.val.1 e.val.2-matrix 1 e.val.1 e.val.2| := by
  obtain ⟨e,h⟩ := penalty_witness p read pos norm
  have bound := h.trans (le_abs_self _)
  rw [penalty_error] at bound
  exact ⟨e,by linarith⟩

theorem accuracy_floor {S : Type*} [Fintype S] (p : S→ℝ) (read : S→Fin 28→Bool)
    (pos : ∀ s,0≤p s) (norm : ∑ s,p s=1) (ε : ℝ)
    (errors : ∀ e : Pair,|moment p read e.val.1 e.val.2-matrix 1 e.val.1 e.val.2|≤ε) : 1/21≤ε := by
  obtain ⟨e,he⟩ := accuracy_witness p read pos norm
  exact he.trans (errors e)

def endpointRead (s : IsingFanoVisibility.Seed) (i : Fin 28) := IsingFanoVisibility.obs s (number.symm i)

theorem endpoint_moments :
    moment (IsingFanoVisibility.mass (6/7)) endpointRead = matrix (6/7) := by
  funext i j
  exact congrFun (congrFun (IsingFanoVisibility.realizes (6/7)) (number.symm i)) (number.symm j)

theorem endpoint_penalty (e : Pair) :
    bondPrediction (moment (IsingFanoVisibility.mass (6/7)) endpointRead) e-bondPrediction (matrix 1) e=1/42 := by
  rw [endpoint_moments,bondPrediction_visible,bondPrediction_visible]
  norm_num

theorem endpoint_accuracy (e : Pair) :
    |moment (IsingFanoVisibility.mass (6/7)) endpointRead e.val.1 e.val.2-matrix 1 e.val.1 e.val.2|=1/21 :=
  IsingFanoVisibility.accuracy_attained _ _ (number.symm.injective.ne e.property.ne)

/-- Every one of the 28 rounded Gram columns attains the minimum. Each has positive
weight in the endpoint ensemble, whose mean energy already equals the ground value. -/
theorem every_rounded (r : Reading) : energy (roundedState r)=135 := by
  let w := IsingFanoVisibility.mass (6/7)
  let slack (s : IsingFanoVisibility.Seed) := w s*((energy (endpointRead s):ℝ)-135)
  have norm : ∑ s,w s=1 := IsingFanoVisibility.normalized _
  have mean := expected_energy w endpointRead norm
  rw [show moment w endpointRead=matrix (6/7) from endpoint_moments,prediction_visible] at mean
  have total : (∑ s,slack s)=0 := by
    simp only [slack,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,norm,one_mul]
    linarith
  have nonneg (s) : 0≤slack s :=
    mul_nonneg (IsingFanoVisibility.nonnegative (by norm_num) le_rfl s)
      (sub_nonneg.mpr (by exact_mod_cast minimum (endpointRead s)))
  have lo := Finset.single_le_sum (f := slack) (fun s _ => nonneg s) (Finset.mem_univ (.inl r))
  rw [total] at lo
  have eq := le_antisymm lo (nonneg _)
  have wp : 0<w (.inl r) := by norm_num [w,IsingFanoVisibility.mass]
  have zero := (mul_eq_zero.mp eq).resolve_left wp.ne'
  change (energy (roundedState r):ℝ)-135=0 at zero
  exact_mod_cast (by linarith : (energy (roundedState r):ℝ)=135)

end PhysicalPnp.IsingFanoBonds
