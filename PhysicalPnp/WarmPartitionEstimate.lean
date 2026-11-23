import PhysicalPnp.ThermalPinning
import PhysicalPnp.GibbsPatterns

/-! Stability of the partition estimate obtained by sequentially fixing
spins to zero. At fixed fugacity 3/4 a degree-four energy bound gives a
uniform accuracy requirement for each observed occupation probability. -/

namespace PhysicalPnp.WarmPartitionEstimate

open ThermalPinning (Bits sector marginal)

abbrev z : ℚ := 3/4

def BoundedFlips (E : Bits d → ℕ) : Prop :=
  ∀ i x b, E (Function.update x i b) ≤ E x + 4

theorem bounded_sector {E : Bits (d+1) → ℕ} (h : BoundedFlips E) (bit : Bool) :
    BoundedFlips (sector E bit) := by
  intro i x b
  simpa only [sector, Fin.cons_update] using h i.succ (Fin.cons bit x) b

theorem bounded_network (G : SignedCut.Network (Fin d) J) [Fintype J]
    (degree : ∀ i, (GibbsPatterns.neighbors G i).card ≤ 4) : BoundedFlips (SignedCut.energy G) := by
  intro i x b
  exact (GibbsPatterns.update_energy G i b x).trans (Nat.add_le_add_left (degree i) _)

theorem marginal_band {E : Bits (d+1) → ℕ} (h : BoundedFlips E) :
    81/337 ≤ marginal E z ∧ marginal E z ≤ 256/337 := by
  let Z (b : Bool) := Gibbs.partition (sector E b) z
  have compare (a b : Bool) : z^4 * Z a ≤ Z b := by
    simp only [Z, Gibbs.partition, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have step := h 0 (Fin.cons a x) b
    rw [Fin.update_cons_zero] at step
    rw [← pow_add]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    simpa [sector, Nat.add_comm] using step
  have a := compare false true
  have b := compare true false
  have pos : 0 < Z false + Z true := add_pos (Gibbs.partition_pos _ (by norm_num)) (Gibbs.partition_pos _ (by norm_num))
  rw [marginal, ThermalPinning.split_partition]
  change 81/337 ≤ Z false / (Z false + Z true) ∧ Z false / (Z false + Z true) ≤ 256/337
  rw [le_div_iff₀ pos, div_le_iff₀ pos]
  norm_num at a b
  constructor <;> linarith only [a,b]

def probabilities : (d : ℕ) → (Bits d → ℕ) → Fin d → ℚ
  | 0, _ => Fin.elim0
  | d+1, E => Fin.cons (marginal E z) (probabilities d (sector E false))

theorem entries (d : ℕ) (E : Bits d → ℕ) :
    List.ofFn (probabilities d E) = ThermalPinning.readings d E z := by
  induction d with
  | zero => simp [ThermalPinning.readings]
  | succ d ih => simp [probabilities, List.ofFn_succ, ThermalPinning.readings, ih]

theorem bounds (d : ℕ) (E : Bits d → ℕ) (h : BoundedFlips E) (i : Fin d) :
    81/337 ≤ probabilities d E i ∧ probabilities d E i ≤ 256/337 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simpa [probabilities] using marginal_band h
    | succ i => simpa [probabilities] using ih _ (bounded_sector h false) i

/-- Input counts can be supplied as rational frequencies. -/
def estimate (E : Bits d → ℕ) (q : Fin d → ℚ) := z^(E (fun _ => false)) / ∏ i, q i

theorem exact_estimate (E : Bits d → ℕ) :
    estimate E (probabilities d E) = Gibbs.partition E z := by
  simpa only [estimate, ← entries, List.prod_ofFn] using ThermalPinning.reconstruct E (z := z) (by norm_num)

def resolution (d k : ℕ) := 20 * (d+1) * (k+1)

theorem resolution_pos (d k : ℕ) : 0 < resolution d k := by unfold resolution; positivity

/-- Inverse-polynomial additive accuracy on each pinned occupation suffices
for any requested multiplicative error 1+1/(k+1) in the positive total. -/
theorem stable (E : Bits d → ℕ) (h : BoundedFlips E) (k : ℕ) (q : Fin d → ℚ)
    (close : ∀ i, |q i - probabilities d E i| ≤ 1 / (resolution d k : ℚ)) :
    let factor := 1 + 1 / ((k:ℚ)+1)
    Gibbs.partition E z ≤ factor * estimate E q ∧ estimate E q ≤ factor * Gibbs.partition E z := by
  let p := probabilities d E
  let R : ℚ := resolution d k
  let u := 1 - 5 / R
  let f : ℚ := 1 + 1 / ((k:ℚ)+1)
  have hR : R = 20*((d:ℚ)+1)*((k:ℚ)+1) := by simp [R, resolution]
  have rpos : 0 < R := by rw [hR]; positivity
  have rbig : 20 ≤ R := by rw [hR]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) d) (Nat.cast_nonneg (α := ℚ) k)]
  have un : 0 < u := by dsimp [u]; have := (div_lt_one rpos).mpr (show 5 < R by linarith); linarith
  have ul : u ≤ 1 := sub_le_self _ (by positivity)
  have comp (i : Fin d) : 0 < p i ∧ 0 < q i ∧ u * p i ≤ q i ∧ u * q i ≤ p i := by
    have pl : (1:ℚ)/5 ≤ p i := (by norm_num : (1:ℚ)/5 ≤ 81/337).trans (bounds d E h i).1
    have e := abs_le.mp (close i)
    change -(1/R) ≤ q i - p i ∧ q i - p i ≤ 1/R at e
    have first : u*p i ≤ q i := by
      dsimp only [u]
      have s := mul_le_mul_of_nonneg_right pl (show 0 ≤ 5/R by positivity)
      simp only [div_eq_mul_inv] at e s ⊢
      nlinarith only [e.1, s]
    have qp : 0 < q i := lt_of_lt_of_le (mul_pos un (by linarith only [pl])) first
    refine ⟨by linarith only [pl], qp, first, ?_⟩
    by_cases le : q i ≤ p i
    · exact (mul_le_of_le_one_left qp.le ul).trans le
    · have s := mul_le_mul_of_nonneg_right (pl.trans (le_of_not_ge le)) (show 0 ≤ 5/R by positivity)
      dsimp only [u]
      simp only [div_eq_mul_inv] at e s ⊢
      nlinarith only [e.2, s]
  have bound1 := Finset.prod_le_prod (s := Finset.univ) (fun (i : Fin d) _ => (mul_pos un (comp i).1).le)
    (fun i _ => (comp i).2.2.1)
  have bound2 := Finset.prod_le_prod (s := Finset.univ) (fun (i : Fin d) _ => (mul_pos un (comp i).2.1).le)
    (fun i _ => (comp i).2.2.2)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at bound1 bound2
  have bern : 1-(d:ℚ)*(5/R) ≤ u^d := by
    simpa only [u, sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (a := -(5/R)) (by dsimp [u] at un; linarith) d
  have inv : (1/f) ≤ u^d := by
    apply le_trans _ bern
    rw [hR]
    dsimp only [f]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) d) (Nat.cast_nonneg (α := ℚ) k)]
  have fpos : 0 < f := by dsimp [f]; positivity
  have fi := (div_le_iff₀ fpos).mp inv
  let P := ∏ i, p i
  let Q := ∏ i, q i
  have pp : 0 < P := Finset.prod_pos fun i _ => (comp i).1
  have qp : 0 < Q := Finset.prod_pos fun i _ => (comp i).2.1
  have compare (a b : ℚ) (apos : 0 < a) (lower : u^d*a ≤ b) : a ≤ f*b :=
    calc
      a ≤ (u^d*f)*a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right fi apos.le
      _ = f*(u^d*a) := by ring
      _ ≤ f*b := mul_le_mul_of_nonneg_left lower fpos.le
  have pq := compare P Q pp bound1
  have qpc := compare Q P qp bound2
  rw [← exact_estimate E]
  let W := z^(E (fun _ => false))
  have wp : 0 ≤ W := by dsimp [W]; positivity
  change W/P ≤ f*(W/Q) ∧ W/Q ≤ f*(W/P)
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ pp qp]
    nlinarith only [mul_le_mul_of_nonneg_left qpc wp]
  · rw [← mul_div_assoc, div_le_div_iff₀ qp pp]
    nlinarith only [mul_le_mul_of_nonneg_left pq wp]

end PhysicalPnp.WarmPartitionEstimate
