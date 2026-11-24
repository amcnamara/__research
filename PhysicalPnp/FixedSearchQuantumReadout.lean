import PhysicalPnp.FixedSearchQuantum

/-! Counting witness recovery at an origin detector on the actual padded files.
The experiment fixes one circuit, instrument, and decoding rule across all
polarity settings. The target is the assignment satisfying the input formula. -/
namespace PhysicalPnp.FixedSearch.Quantum

open QuantumCausalFiles (Circuit)

noncomputable section
variable {A : Type*} [Fintype A]

/-- A detector outcome may propose several different assignments.
Postprocessing has no direct access to the raw file. -/
def listSuccess (p : ℕ) (a : Fin d) (c : Circuit (width p a))
    (M : OriginPOVM (width p a) A) (guesses : A→Finset (Fin d→Bool)) (v : Fin d→Bool) : ℝ :=
  ∑z, if v∈guesses z then probability c M (fileBits p a v) z else 0

/-- Summing over all files counts each list precisely once for each witness
it contains, weighted by the common probability of its observed outcome. -/
theorem list_total (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (physical : Unitary c)
    (M : OriginPOVM (width p a) A) (early : c.length < firstSign p a)
    (guesses : A→Finset (Fin d→Bool)) :
    ∑v,listSuccess p a c M guesses v =
      ∑z,((guesses z).card : ℝ)*probability c M (fileBits p a (fun _=>false)) z := by
  classical
  let base := fileBits p a (fun _=>false)
  calc
    _ = ∑v : Fin d→Bool, ∑z,if v∈guesses z then probability c M base z else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      unfold listSuccess
      apply Finset.sum_congr rfl
      intro z _
      rw [identical p a c physical M early v (fun _=>false) z]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [←Finset.sum_filter,Finset.filter_univ_mem,Finset.sum_const]
      simp only [nsmul_eq_mul,base]

theorem list_total_le (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (physical : Unitary c)
    (M : OriginPOVM (width p a) A) (early : c.length < firstSign p a)
    (guesses : A→Finset (Fin d→Bool)) (K : ℕ) (cap : ∀z,(guesses z).card≤K) :
    ∑v,listSuccess p a c M guesses v ≤ K := by
  rw [list_total p a c physical M early]
  calc
    _ ≤ ∑z,(K:ℝ)*probability c M (fileBits p a (fun _=>false)) z := by
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap z) (probability_nonneg ..)
    _ = _ := by rw [←Finset.mul_sum,probability_sum c physical M,mul_one]

theorem list_average_le (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (physical : Unitary c)
    (M : OriginPOVM (width p a) A) (early : c.length < firstSign p a)
    (guesses : A→Finset (Fin d→Bool)) (K : ℕ) (cap : ∀z,(guesses z).card≤K) :
    (∑v,listSuccess p a c M guesses v)/(Fintype.card (Fin d→Bool) : ℝ) ≤ K/(2:ℝ)^d := by
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (list_total_le p a c physical M early guesses K cap) (by positivity)

/-- Every outcome returns one proposed assignment. The unique model of each
file is its sign word, so membership of the proposal in this singleton is
the ordinary CNF validation test. -/
def guessSuccess (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (M : OriginPOVM (width p a) A)
    (guess : A→Fin d→Bool) (v : Fin d→Bool) : ℝ :=
  listSuccess p a c M (fun z=>{guess z}) v

theorem guess_validates (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (M : OriginPOVM (width p a) A)
    (guess : A→Fin d→Bool) (v : Fin d→Bool) :
    guessSuccess p a c M guess v =
      ∑z, if (Padded.formula p a v).eval (guess z) then probability c M (fileBits p a v) z else 0 := by
  simp only [guessSuccess,listSuccess,Finset.mem_singleton,Padded.forced,eq_comm (a:=v)]

theorem guess_total (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (physical : Unitary c)
    (M : OriginPOVM (width p a) A) (early : c.length < firstSign p a)
    (guess : A→Fin d→Bool) : ∑v,guessSuccess p a c M guess v = 1 := by
  unfold guessSuccess
  rw [list_total p a c physical M early]
  simpa only [Finset.card_singleton,Nat.cast_one,one_mul] using probability_sum c physical M _

/-- A common randomized decoder can choose any normalized probability vector
on assignments after observing each outcome. Its total success is again one.
The identity only uses the row sums of the decoder. -/
theorem stochastic_total (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (physical : Unitary c)
    (M : OriginPOVM (width p a) A) (early : c.length < firstSign p a)
    (decode : A → (Fin d→Bool) → ℝ) (normalized : ∀z, ∑v,decode z v=1) :
    (∑v : Fin d→Bool, ∑z,probability c M (fileBits p a v) z * decode z v) = 1 := by
  let base := fileBits p a (fun _=>false)
  calc
    _ = ∑v : Fin d→Bool, ∑z,probability c M base z * decode z v := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro z _
      rw [identical p a c physical M early v (fun _=>false) z]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum,normalized,mul_one]
      exact probability_sum c physical M base

/-- The complete witness has uniform-prior success exactly one in `2^d`
before even its first sign can reach the detector. Every file is satisfiable. -/
theorem uniform_witness (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (physical : Unitary c)
    (M : OriginPOVM (width p a) A) (early : c.length < firstSign p a) (guess : A→Fin d→Bool) :
    (∀v,HistoryCNF.BinarySAT (List.ofFn (fileBits p a v))) ∧
    (∑v,guessSuccess p a c M guess v)/(Fintype.card (Fin d→Bool) : ℝ) = 1/(2:ℝ)^d := by
  constructor
  · intro v
    rw [spelling]
    exact Padded.satisfiable p a v
  · rw [guess_total p a c physical M early]
    simp

/-- Success probability at least two thirds on each witness requires enough
layers for a signal from the first sign. -/
theorem required_depth (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (physical : Unitary c)
    (M : OriginPOVM (width p a) A) (guess : A→Fin d→Bool)
    (reliable : ∀v,(2/3:ℝ) ≤ guessSuccess p a c M guess v) : firstSign p a ≤ c.length := by
  by_contra! early
  have count : (2:ℝ)^d * (2/3) ≤ 1 := by
    rw [←guess_total p a c physical M early guess]
    simpa using Finset.sum_le_sum (fun v (_ : v∈(Finset.univ : Finset (Fin d→Bool)))=>reliable v)
  have nonempty : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have two : (2:ℝ) ≤ 2^d := by
    simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) nonempty
  linarith

end
end PhysicalPnp.FixedSearch.Quantum
