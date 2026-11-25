import PhysicalPnp.FoldedPulseSturmSkip

/-! A clocked random walk on the aligned sample sites. At a pulse peak it
attempts a fair move only once per (2^j) ticks on average. Its invariant
law and the cost of one update both follow from the actual integer circuit. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Waiting

open RobustWitness (Formula)
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Propose moving one step around a cycle in either direction with a fair bit. -/
def proposal (next : Equiv.Perm I) (i k : I) : ℚ :=
  (if next i = k then 1/2 else 0) + (if next k = i then 1/2 else 0)

omit [Fintype I] in
theorem proposal_symm (next : Equiv.Perm I) (i k : I) : proposal next i k = proposal next k i := by
  simp only [proposal, add_comm]

theorem proposal_total (next : Equiv.Perm I) (i : I) : ∑ k, proposal next i k = 1 := by
  have back (k : I) : next k = i ↔ k = next.symm i := next.apply_eq_iff_eq_symm_apply
  norm_num [proposal,Finset.sum_add_distrib,back]

def weight (live : I → Bool) (j : ℕ) (i : I) : ℕ := if live i then 2^j else 1

def kernel (next : Equiv.Perm I) (live : I → Bool) (j : ℕ) (i k : I) : ℚ :=
  proposal next i k / weight live j i + if i = k then 1-1/(weight live j i : ℚ) else 0

omit [Fintype I] [DecidableEq I] in
theorem weight_pos (live : I → Bool) (j : ℕ) (i : I) : 0 < weight live j i := by
  unfold weight
  split <;> positivity

theorem stochastic (next : Equiv.Perm I) (live : I → Bool) (j : ℕ) (i : I) :
    (∀ k, 0 ≤ kernel next live j i k) ∧ ∑ k, kernel next live j i k = 1 := by
  have pos : (0:ℚ) < weight live j i := by exact_mod_cast weight_pos live j i
  have one : (1:ℚ) ≤ weight live j i := by exact_mod_cast weight_pos live j i
  constructor
  · intro k
    have nonneg : 0 ≤ proposal next i k := by unfold proposal; split <;> split <;> norm_num
    apply add_nonneg (div_nonneg nonneg pos.le)
    split
    · exact sub_nonneg.mpr ((div_le_one pos).mpr one)
    · exact le_rfl
  · simp only [kernel,Finset.sum_add_distrib,←Finset.sum_div,proposal_total]
    simp

omit [Fintype I] in
theorem balance (next : Equiv.Perm I) (live : I → Bool) (j : ℕ) (i k : I) :
    (weight live j i : ℚ)*kernel next live j i k = (weight live j k : ℚ)*kernel next live j k i := by
  by_cases same : i=k
  · subst k; rfl
  · have a : (weight live j i : ℚ) ≠ 0 := by exact_mod_cast (weight_pos live j i).ne'
    have b : (weight live j k : ℚ) ≠ 0 := by exact_mod_cast (weight_pos live j k).ne'
    simp only [kernel,same,Ne.symm same,if_false,add_zero,proposal_symm next i k]
    field_simp

/-- Balance and normalization give an actual stationary mass on the finite chain. -/
theorem invariant (next : Equiv.Perm I) (live : I → Bool) (j : ℕ) (k : I) :
    ∑ i, (weight live j i : ℚ)*kernel next live j i k = weight live j k := by
  simp_rw [fun i => balance next live j i k]
  rw [←Finset.mul_sum, (stochastic next live j k).2, mul_one]

/-- The integer pulse gate is queried at the aligned grid centers. -/
def peak (F : Formula n) (i : Fin (4^n)) := Sturm.reading F i.val

theorem peak_count (F : Formula n) : ∑ i, (peak F i).toNat = models F := by
  have onGrid (i : Fin (4^n)) : peak F i = Sturm.hit n (F.eval ·) i.val := Sturm.reading_hit F i.isLt
  simp_rw [onGrid]
  rw [Fin.sum_univ_eq_sum_range (fun k => (Sturm.hit n (F.eval ·) k).toNat)]
  exact
    (Sturm.hit_count n (F.eval ·)).trans (QuarterPulse.liveCount_eq_card n _)

theorem total_weight (F : Formula n) (j : ℕ) :
    (∑ i, weight (peak F) j i) + models F = 4^n + 2^j*models F := by
  rw [←peak_count F, ←Finset.sum_add_distrib, Finset.mul_sum]
  have eq (i : Fin (4^n)) : weight (peak F) j i + (peak F i).toNat = 1 + 2^j*(peak F i).toNat := by
    cases h : peak F i <;> simp [weight,h,Nat.add_comm]
  simp_rw [eq]
  simp [Finset.sum_add_distrib]

theorem peak_weight (F : Formula n) (j : ℕ) :
    ∑ i, (peak F i).toNat * weight (peak F) j i = 2^j * models F := by
  rw [←peak_count F,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : peak F i <;> simp [weight,h]

/-- Trying all exponents from 0 through 2n includes a setting where the
stationary peak probability is at least one half and mean weight is below three. -/
theorem palette (F : Formula n) (positive : 0 < models F) :
    ∃ j ≤ 2*n, 2*(∑ i, (peak F i).toNat * weight (peak F) j i) ≥ ∑ i, weight (peak F) j i ∧
      ∑ i, weight (peak F) j i < 3*4^n := by
  have grid : (2:ℕ)^(2*n) = 4^n := by rw [pow_mul]; norm_num
  have existsj : ∃ j : ℕ, 4^n ≤ 2^j * models F :=
    ⟨2*n, by rw [grid]; exact Nat.le_mul_of_pos_right _ positive⟩
  let j := Nat.find existsj
  have enough : 4^n ≤ 2^j*models F := Nat.find_spec existsj
  have cap : j ≤ 2*n := Nat.find_min' existsj (by rw [grid]; exact Nat.le_mul_of_pos_right _ positive)
  have mcap : models F ≤ 4^n := by
    rw [←peak_count F]
    calc
      _ ≤ ∑ _ : Fin (4^n), 1 := Finset.sum_le_sum fun i _ => by cases peak F i <;> decide
      _ = _ := by simp
  have limited : 2^j*models F < 2*4^n := by
    cases j' : j with
    | zero =>
      simp only [pow_zero,one_mul]
      have p : 0 < (4:ℕ)^n := by positivity
      omega
    | succ k =>
      have before : ¬4^n ≤ 2^k*models F := Nat.find_min existsj (by change k<j; omega)
      rw [pow_succ,mul_comm (2^k) 2,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge before) (by decide)
  have total := total_weight F j
  refine ⟨j,cap,?_,?_⟩
  · rw [peak_weight]; omega
  · omega

theorem raw_palette (w : Word) :
    HistoryCNF.BinarySAT w ↔
    ∃ j ≤ 2*(RobustWitness.load w).names,
      let live := peak (RobustWitness.load w).source
      2*(∑ i, (live i).toNat * weight live j i) ≥ ∑ i, weight live j i := by
  let F := (RobustWitness.load w).source
  have outcome : 0 < models F ↔ HistoryCNF.BinarySAT w :=
    (models_pos F).trans (RobustWitness.load_sat w)
  constructor
  · intro yes
    obtain ⟨j,b,h,_⟩ := palette F (outcome.mpr yes)
    exact ⟨j,b,h⟩
  · rintro ⟨j,_,h⟩
    apply outcome.mp
    by_contra! zero
    have m : models F=0 := by omega
    change 2*(∑ i, (peak F i).toNat * weight (peak F) j i) ≥ ∑ i, weight (peak F) j i at h
    rw [peak_weight,m,mul_zero,mul_zero] at h
    have total := total_weight F j
    rw [m,mul_zero,add_zero,add_zero] at total
    have p : 0 < (4:ℕ)^(RobustWitness.load w).names := by positivity
    omega

end PhysicalPnp.FoldedSAT.Pulse.Waiting
