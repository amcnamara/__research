import PhysicalPnp.PairHiddenQuantumBlock
import PhysicalPnp.PairHiddenOptimum
import Mathlib.Data.Matrix.Basic

/-! Phase words of independent five-qubit pentagons form a complete global
measurement basis. The density operator has integer numerators and common
denominator `32^b`. We retain coherences when tracing away unobserved qubits.
For the five-qubit construction see Wolfram Helwig, *Absolutely Maximally
Entangled Qudit Graph States*, https://arxiv.org/abs/1306.2879. -/

namespace PhysicalPnp.PairHiddenQuantumTensor

abbrev Word (b : ℕ) := Fin b → PairHiddenQuantumBlock.Word
abbrev Site (b : ℕ) := Fin b × Fin 5

def amp (m x : Word b) : ℤ := ∏ s, PairHiddenQuantumBlock.amp (m s) (x s)

def overlap (m n : Word b) : ℤ := ∑ x, amp m x * amp n x

theorem word_count (b : ℕ) : Fintype.card (Word b)=2^(5*b) := by
  simp [Word, PairHiddenQuantumBlock.Word, Fintype.card_fun, pow_mul]

theorem site_count (b : ℕ) : Fintype.card (Site b)=5*b := by
  simp [Site, Nat.mul_comm]

/-- Number the five positions of each pentagon consecutively in an ordinary bit word. -/
def bits (b : ℕ) : Word b ≃ (Fin (5*b) → Bool) :=
  (Equiv.curry (Fin b) (Fin 5) Bool).symm.trans
    (Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm b 5))) (Equiv.refl Bool))

theorem amp_sq (m x : Word b) : amp m x * amp m x=1 := by
  simp only [amp, ← Finset.prod_mul_distrib, PairHiddenQuantumBlock.amp_sq, Finset.prod_const_one]

private theorem delta_product (m n : Word b) :
    (∏ s, if m s=n s then (32:ℤ) else 0)=if m=n then 32^b else 0 := by
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

theorem overlap_eq (m n : Word b) : overlap m n=if m=n then 32^b else 0 := by
  unfold overlap amp
  rw [show (∑ x : Word b, (∏ s, PairHiddenQuantumBlock.amp (m s) (x s)) *
        ∏ s, PairHiddenQuantumBlock.amp (n s) (x s)) =
      ∏ s, PairHiddenQuantumBlock.overlap (m s) (n s) from by
    simp only [← Finset.prod_mul_distrib, PairHiddenQuantumBlock.overlap]
    exact (Fintype.prod_sum (fun s (x : PairHiddenQuantumBlock.Word) =>
      PairHiddenQuantumBlock.amp (m s) x * PairHiddenQuantumBlock.amp (n s) x)).symm]
  simp only [PairHiddenQuantumBlock.overlap_eq, delta_product]

/-- Column completeness on the computational basis. -/
theorem complete_eq (x y : Word b) :
    (∑ m : Word b, amp m x*amp m y)=if x=y then 32^b else 0 := by
  unfold amp
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s (v : PairHiddenQuantumBlock.Word) =>
    PairHiddenQuantumBlock.amp v (x s) * PairHiddenQuantumBlock.amp v (y s))]
  simp only [PairHiddenQuantumBlock.complete_eq, delta_product]

/-- Squared inner product in the normalized tensor basis. -/
def read (prepared outcome : Word b) : ℚ := ((overlap prepared outcome:ℚ)/32^b)^2

theorem read_eq (m n : Word b) : read m n=if m=n then 1 else 0 := by
  by_cases h : m=n <;> simp [read, overlap_eq, h]

/-- The normalized complex tensor ket in the computational basis. -/
noncomputable def ket (m x : Word b) : ℂ := ∏ s, PairHiddenQuantumBlock.ket (m s) (x s)

theorem ket_overlap (m n : Word b) :
    (∑x : Word b, starRingEnd ℂ (ket m x) * ket n x) = if m=n then 1 else 0 := by
  simp only [ket, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s (v : PairHiddenQuantumBlock.Word) =>
    starRingEnd ℂ (PairHiddenQuantumBlock.ket (m s) v) * PairHiddenQuantumBlock.ket (n s) v)]
  simp [PairHiddenQuantumBlock.ket_overlap, Fintype.prod_ite_zero, funext_iff]

end PhysicalPnp.PairHiddenQuantumTensor
