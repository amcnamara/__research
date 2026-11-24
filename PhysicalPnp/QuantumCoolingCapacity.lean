import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! One closed, reversible preparation starts with a maximally mixed system
and a fixed pure reservoir basis state. An arbitrary joint complex unitary
incorporates the choice of final measurement basis. The final reservoir is
unrestricted, and every accepted system label is counted. The elementary
rank bound here is the flat-spectrum case of Ky Fan's variational principle,
https://doi.org/10.1073/pnas.35.11.652. -/
namespace PhysicalPnp.QuantumCoolingCapacity

noncomputable section

abbrev Joint (S A : Type*) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] :=
  Matrix.unitaryGroup (S×A) ℂ

/-- Both normalization identities follow from complex unitarity. -/
theorem row {X : Type*} [Fintype X] [DecidableEq X] (U : Matrix.unitaryGroup X ℂ) (y : X) :
    ∑x,Complex.normSq (U y x)=1 := by
  have entry := congrArg (fun M : Matrix X X ℂ=>M y y) U.property.2
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_one]
  calc (∑x,(Complex.normSq (U y x):ℂ))=∑x,U y x*star (U y x) :=
         Finset.sum_congr rfl (fun x _=>(Complex.mul_conj (U y x)).symm)
       _=1 := by simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
         Matrix.one_apply_eq] using entry

theorem column {X : Type*} [Fintype X] [DecidableEq X] (U : Matrix.unitaryGroup X ℂ) (x : X) :
    ∑y,Complex.normSq (U y x)=1 := by
  have entry := congrArg (fun M : Matrix X X ℂ=>M x x) U.property.1
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_one]
  calc (∑y,(Complex.normSq (U y x):ℂ))=∑y,star (U y x)*U y x :=
         Finset.sum_congr rfl (fun y _=>Complex.normSq_eq_conj_mul_self)
       _=1 := by simpa only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
         Matrix.one_apply_eq] using entry

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Average the Born probabilities of the orthogonal input states
(s,seed), each populated with probability 1/card S. -/
def outcome (U : Joint S A) (seed : A) (y : S×A) : ℝ :=
  (∑s : S,Complex.normSq (U y (s,seed)))/(Fintype.card S:ℝ)

def success (U : Joint S A) (seed : A) (good : Finset S) : ℝ :=
  ∑s∈good,∑a : A,outcome U seed (s,a)

theorem outcome_nonneg (U : Joint S A) (seed : A) (y : S×A) : 0≤outcome U seed y :=
  div_nonneg (Finset.sum_nonneg (fun s _=>Complex.normSq_nonneg (U y (s,seed)))) (Nat.cast_nonneg _)

theorem outcome_le (U : Joint S A) (seed : A) (y : S×A) : outcome U seed y≤1/(Fintype.card S:ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    (∑s : S,Complex.normSq (U y (s,seed)))≤∑s : S,∑a : A,Complex.normSq (U y (s,a)) :=
      Finset.sum_le_sum (fun s _=>Finset.single_le_sum (fun a _=>Complex.normSq_nonneg (U y (s,a)))
        (Finset.mem_univ seed))
    _=∑x : S×A,Complex.normSq (U y x) := (Fintype.sum_prod_type (fun x : S×A=>Complex.normSq (U y x))).symm
    _=1 := row U y

theorem normalized [Nonempty S] (U : Joint S A) (seed : A) : (∑y : S×A,outcome U seed y)=1 := by
  simp only [outcome,←Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [column,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem success_nonneg (U : Joint S A) (seed : A) (good : Finset S) : 0≤success U seed good :=
  Finset.sum_nonneg (fun s _=>Finset.sum_nonneg (fun a _=>outcome_nonneg U seed (s,a)))

theorem capacity (U : Joint S A) (seed : A) (good : Finset S) :
    success U seed good≤(Fintype.card A:ℝ)*good.card/Fintype.card S := by
  calc
    _≤∑_s∈good,∑_a : A,1/(Fintype.card S:ℝ) :=
      Finset.sum_le_sum (fun s _=>Finset.sum_le_sum (fun a _=>outcome_le U seed (s,a)))
    _=_ := by simp [nsmul_eq_mul,div_eq_mul_inv]; ring

theorem le_one (U : Joint S A) (seed : A) (good : Finset S) : success U seed good≤1 := by
  cases isEmpty_or_nonempty S with
  | inl empty =>
    letI := empty
    have h : good=∅ := Finset.eq_empty_of_isEmpty good
    simp [h,success]
  | inr inhabited =>
    letI := inhabited
    calc
      _≤∑s : S,∑a : A,outcome U seed (s,a) := Finset.sum_le_univ_sum_of_nonneg
        (fun s=>Finset.sum_nonneg (fun a _=>outcome_nonneg U seed (s,a)))
      _=1 := (Fintype.sum_prod_type (outcome U seed)).symm.trans (normalized U seed)

theorem cap (U : Joint S A) (seed : A) (good : Finset S) :
    success U seed good≤min 1 ((Fintype.card A:ℝ)*good.card/Fintype.card S) :=
  le_min (le_one U seed good) (capacity U seed good)

/-- Additional maximally mixed workspace can have arbitrary finite positive
dimension. Its final label is unrestricted and its dimension cancels. -/
theorem mixed_workspace {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (U : Joint (S×M) A) (seed : A) (good : Finset S) :
    success U seed (good ×ˢ (Finset.univ : Finset M))≤(Fintype.card A:ℝ)*good.card/Fintype.card S := by
  have bound := capacity U seed (good ×ˢ (Finset.univ : Finset M))
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_prod,Nat.cast_mul] at bound
  have dim : (Fintype.card M:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [←mul_assoc,mul_div_mul_right _ _ dim] at bound
  exact bound

theorem four_fifths_dimension (U : Joint S A) (seed : A) (good : Finset S)
    (target : 4/5≤success U seed good) : 4*Fintype.card S≤5*Fintype.card A*good.card := by
  by_cases empty : Fintype.card S=0
  · simp [empty]
  · have positive : 0<(Fintype.card S:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
    have bound := (le_div_iff₀ positive).mp (target.trans (capacity U seed good))
    exact_mod_cast (show (4:ℝ)*Fintype.card S≤5*Fintype.card A*good.card by linarith)

theorem singleton_qubits {s a : ℕ} (U : Joint S A) (seed : A) (g : S)
    (system : Fintype.card S=2^s) (reservoir : Fintype.card A=2^a) (target : 1/2<success U seed {g}) :
    s≤a := by
  have bound := target.trans_le (capacity U seed {g})
  simp only [system,reservoir,Finset.card_singleton,Nat.cast_one,mul_one,Nat.cast_pow,Nat.cast_ofNat] at bound
  have positive : (0:ℝ)<2^s := by positivity
  have dimension := (lt_div_iff₀ positive).mp bound
  have strict : (2:ℕ)^s<2^(a+1) := by
    exact_mod_cast (show (2:ℝ)^s<2^(a+1) by rw [pow_succ]; linarith)
  exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp strict)

theorem four_fifths_qubits {s a : ℕ} (U : Joint S A) (seed : A) (g : S)
    (system : Fintype.card S=2^s) (reservoir : Fintype.card A=2^a) (target : 4/5≤success U seed {g}) :
    s≤a := singleton_qubits U seed g system reservoir (lt_of_lt_of_le (by norm_num) target)

theorem hundred {a : ℕ} (U : Joint (Fin 100→Bool) (Fin a→Bool)) (seed : Fin a→Bool) (g : Fin 100→Bool)
    (target : 4/5≤success U seed {g}) : 100≤a :=
  four_fifths_qubits U seed g (by simp [Fintype.card_fun]) (by simp [Fintype.card_fun]) target

end
end PhysicalPnp.QuantumCoolingCapacity
