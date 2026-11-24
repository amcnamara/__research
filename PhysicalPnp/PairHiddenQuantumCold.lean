import PhysicalPnp.PairHiddenQuantumTensor
import PhysicalPnp.PairQuantumRawLayout
import PhysicalPnp.ClauseParityVerifier
import PhysicalPnp.Gibbs

/-! For the complete graph basis, a global read returns the label of the
prepared eigenvector. In a sufficiently cold ensemble of clause-violation
energies it returns a satisfying label with probability at least four fifths
on every yes input. The source and time to prepare the ensemble are open. -/

namespace PhysicalPnp.PairHiddenQuantumCold

open PairHiddenQuantumTensor (read read_eq)
abbrev Labels := PairHiddenQuantumTensor.Word

def outcome (E : Labels b→ℕ) (q : ℚ) (k : Labels b) :=
  (∑m,q^E m*read m k)/Gibbs.partition E q

theorem outcome_eq (E : Labels b→ℕ) (q : ℚ) (k : Labels b) :
    outcome E q k=q^E k/Gibbs.partition E q := by simp [outcome,read_eq,apply_ite]

def success (E : Labels b→ℕ) (q : ℚ) := ∑k,if E k=0 then outcome E q k else 0
private def good (E : Labels b→ℕ) (q : ℚ) := ∑k,if E k=0 then q^E k else 0
private def bad (E : Labels b→ℕ) (q : ℚ) := ∑k,if E k=0 then 0 else q^E k

private theorem ratio (E : Labels b→ℕ) (q : ℚ) : success E q=good E q/Gibbs.partition E q := by
  simp only [success,good,outcome_eq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : E k=0 <;> simp [h]

private theorem parts (E : Labels b→ℕ) (q : ℚ) : Gibbs.partition E q=good E q+bad E q := by
  simp only [Gibbs.partition,good,bad,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : E m=0 <;> simp [h]

def cold (b : ℕ) : ℚ := 1/(4*(2:ℚ)^(5*b))

theorem dyadic (b : ℕ) : cold b=1/(2:ℚ)^(5*b+2) := by rw [cold,pow_add]; ring

private theorem temperature (b : ℕ) : 0<cold b ∧ cold b≤1/2 ∧ (2:ℚ)^(5*b)*cold b=1/4 := by
  have mag : (1:ℚ)≤2^(5*b) := one_le_pow₀ (by norm_num)
  have existsMag : (2:ℚ)^(5*b)≠0 := by positivity
  unfold cold
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  · field_simp; ring

private theorem positive_mass (E : Labels b→ℕ) (q : ℚ) (zero : ∃m,E m=0) : 1≤good E q := by
  obtain ⟨m,hm⟩ := zero
  have nonneg (x : Labels b) : 0≤(if E x=0 then q^E x else 0) := by
    by_cases h : E x=0 <;> simp [h]
  simpa only [good,hm,if_pos rfl,pow_zero] using
    (Finset.single_le_sum (fun x _=>nonneg x) (Finset.mem_univ m))

private theorem bad_bound (E : Labels b→ℕ) : bad E (cold b)≤1/4 := by
  obtain ⟨positive,small,product⟩ := temperature b
  calc
    _≤∑_ : Labels b,cold b := by
      apply Finset.sum_le_sum
      intro m _
      cases h : E m with
      | zero => simp [positive.le]
      | succ k =>
        simp only [Nat.succ_ne_zero,if_false,pow_succ]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ positive.le (by linarith) (n:=k)) positive.le).trans_eq (one_mul _)
    _=1/4 := by
      rw [Finset.sum_const,Finset.card_univ,PairHiddenQuantumTensor.word_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact product

theorem reliable (E : Labels b→ℕ) (zero : ∃m,E m=0) : 4/5≤success E (cold b) := by
  rw [ratio]
  apply (le_div_iff₀ (Gibbs.partition_pos E (temperature b).1)).mpr
  rw [parts]
  linarith [positive_mass E (cold b) zero,bad_bound E]

theorem no_success (E : Labels b→ℕ) (q : ℚ) (none : ¬∃m,E m=0) : success E q=0 := by
  have misses (m) : E m≠0 := fun h=>none ⟨m,h⟩
  simp [success,misses]

def blocks (w : Word) := PairQuantumRawLayout.blocks (ClauseParityFixedInput.spinCount w.length)
def cost (w : Word) (m : Labels (blocks w)) := HotReadout.violations (PairQuantumRawLayout.formula w)
  (fun s=>m s.1 s.2)

theorem raw_zero (w : Word) : HistoryCNF.BinarySAT w ↔ ∃m,cost w m=0 := by
  rw [PairQuantumRawLayout.sat]
  refine ⟨fun ⟨x,h⟩=>⟨fun i j=>x (i,j),(HotReadout.violations_zero ..).mpr h⟩,
    fun ⟨m,h⟩=>⟨_,(HotReadout.violations_zero ..).mp h⟩⟩

theorem witness_probability (w : Word) :
    (HistoryCNF.BinarySAT w → 4/5≤success (cost w) (cold (blocks w))) ∧
    (¬HistoryCNF.BinarySAT w → success (cost w) (cold (blocks w))=0) :=
  ⟨fun h=>reliable _ ((raw_zero w).mp h),fun h=>no_success _ _ (fun u=>h ((raw_zero w).mpr u))⟩

theorem mean_threshold (w : Word) :
    Gibbs.meanEnergy (cost w) (cold (blocks w))<1/2 ↔ HistoryCNF.BinarySAT w := by
  obtain ⟨pos,small,cap⟩ := temperature (blocks w)
  constructor
  · intro h
    by_contra no
    have bound := Gibbs.mean_ge_one_of_no_zero (E:=cost w) pos (fun u=>no ((raw_zero w).mpr u))
    linarith
  · intro h
    have bound := Gibbs.mean_le_of_zero pos small ((raw_zero w).mp h)
    rw [PairHiddenQuantumTensor.word_count,Nat.cast_pow,Nat.cast_ofNat,cap] at bound
    linarith

def prediction (V : Machine) (s t : Polynomial ℕ) : Language := fun x=>
  let w := HistoryCNF.serialize (ParsimoniousCNF.verifierCNF V x (s.eval x.length) (t.eval x.length))
  decide (Gibbs.meanEnergy (cost w) (cold (blocks w))<1/2)

theorem same_language (V : Machine) (s t : Polynomial ℕ) :
    prediction V s t=ClauseParityVerifier.language V s t := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [prediction,decide_eq_true_eq,mean_threshold,HistoryCNF.serialize_sat_iff,
    ClauseParityVerifier.language,ClauseParityVerifier.ternary_correct]

theorem p_equals_np_iff : PEqualsNP ↔ ∀(V : Machine) (s t : Polynomial ℕ),
    (∀x,Thermal.TotalAt V x (s.eval x.length) (t.eval x.length)) → InP (prediction V s t) := by
  simp only [same_language,ClauseParityVerifier.p_equals_np_iff]

end PhysicalPnp.PairHiddenQuantumCold
