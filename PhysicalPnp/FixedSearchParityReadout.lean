import PhysicalPnp.FixedSearchParityWitness
import PhysicalPnp.QuantumRawParity

/-! A coherent physical read fixes the first greedy bit. Even a continuation
given the entire sign vector after that read must pass the original CNF check. -/
namespace PhysicalPnp.FixedSearch.ParityWitness

open QuantumRawParity (Bits Address rawBit)
open QuantumSearchHybrid (Reader State)
open QuantumSearchDecision (Measurement probability)
open ClauseOverlapLadder (total)

/-- The first reply b commits the assignment to !b. The next n bits may
be chosen by any later computation. -/
def accepts (x : Bits n) (b : Bool) (rest : Word) : Bool :=
  decide (rest.length = n) && (core x).eval (assignment ((!b)::rest))

theorem first_required (x : Bits n) (b : Bool) (rest : Word) (ok : accepts x b rest = true) :
    b = total x := by
  simp only [accepts,Bool.and_eq_true] at ok
  have eq := congrFun ((forced x _).mp ok.2) 0
  simpa [assignment,witness] using congrArg Bool.not eq

def completeTail (x : Bits n) : Word := List.ofFn (Fin.tail (witness x))

theorem tail_exact (x : Bits n) (b : Bool) : accepts x b (completeTail x) = decide (b = total x) := by
  by_cases h : b = total x
  · subst b
    have whole : (!total x)::completeTail x = List.ofFn (witness x) := by
      rw [List.ofFn_succ]
      simp only [witness,ClauseOverlapLadder.path_first]
      rfl
    have len : (completeTail x).length = n := by simp [completeTail]
    rw [accepts,len,whole,assignment_full]
    simp only [decide_true,Bool.true_and]
    exact (forced x _).mpr rfl
  · have wrong : accepts x b (completeTail x) = false :=
      Bool.eq_false_iff.mpr (fun ok => h (first_required x b _ ok))
    simp [wrong,h]

def verified (x : Bits n) (p : ℝ) (after : Bool → Word) : ℝ :=
  (if accepts x true (after true) then p else 0) +
  (if accepts x false (after false) then 1-p else 0)

private theorem bound (x : Bits n) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (after : Bool → Word) :
    verified x p after ≤ if total x then p else 1-p := by
  have invalid (b : Bool) (h : b ≠ total x) : accepts x b (after b) = false :=
    Bool.eq_false_iff.mpr (fun ok => h (first_required x b _ ok))
  cases bit : total x with
  | false =>
    have off := invalid true (by simp [bit])
    cases result : accepts x false (after false) <;> simp [verified,bit,off,result]
    linarith
  | true =>
    have off := invalid false (by simp [bit])
    cases result : accepts x true (after true) <;> simp [verified,bit,off,result,hp]

theorem complete_probability (x : Bits n) (p : ℝ) :
    verified x p (fun _ => completeTail x) = if total x then p else 1-p := by
  cases h : total x <;> simp [verified,tail_exact,h]

noncomputable section
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- With fewer than n/2 coherent probes in the first round, the uniform
chance of a complete checked witness is at most one half. Later candidate
bits may even depend on the full input and the measurement outcome. -/
theorem coherent_witness_bound (r : Reader (Address n) K)
    (gate : ℕ → Address n → Bool → K →ₗᵢ[ℂ] K) (test : Measurement (State (Address n) K) H)
    (t : ℕ) (few : 2*t < n) (after : Bits n → Bool → Word) :
    (∑x : Bits n,verified x (probability test (QuantumRawParity.run r gate (rawBit x) t)) (after x)) /
      (2:ℝ)^n ≤ 1/2 := by
  rw [←QuantumRawParity.uniform_success r gate test t few]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  rw [QuantumRawParity.decision]
  let ψ := QuantumRawParity.run r gate (rawBit x) t
  have h : ‖test.accept ψ‖ ≤ 1 :=
    (test.contracts ψ).trans_eq (QuantumRawParity.normalized r gate _ t)
  exact bound x _ (sq_nonneg _) (by change ‖test.accept ψ‖^2 ≤ 1; nlinarith [norm_nonneg (test.accept ψ)]) _

theorem coherent_witness_attains (r : Reader (Address n) K)
    (gate : ℕ → Address n → Bool → K →ₗᵢ[ℂ] K) (test : Measurement (State (Address n) K) H)
    (t : ℕ) (few : 2*t < n) :
    (∑x : Bits n,verified x (probability test (QuantumRawParity.run r gate (rawBit x) t))
      (fun _ => completeTail x)) / (2:ℝ)^n = 1/2 := by
  simpa only [complete_probability,QuantumRawParity.decision] using QuantumRawParity.uniform_success r gate test t few

end
end PhysicalPnp.FixedSearch.ParityWitness
