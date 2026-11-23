import PhysicalPnp.PairHiddenCapacity
import PhysicalPnp.PairHiddenMasks
import PhysicalPnp.PairShareDensityWeights
import Mathlib.Data.Real.Basic

/-! The elementary atom bound is sufficient at every size once the
number of physical spins is fixed. The attaining encoder is systematic;
necessity allows arbitrary preparations and any exact decoder. -/

namespace PhysicalPnp.PairHiddenOptimum

open PairGroundIdentifiability (Law Bits SamePairs uniform normalize normalized_pairs uniform_pairs)
open PairShareDensity (Mask Site Micro decode)
open PairHiddenMasks (masks)

private def delta (v z : Bits (Fin n)) : ℚ := if z=v then 1 else 0

private theorem total (m : Fin n→Mask k) (v : Bits (Fin n)) :
    (∑x : Micro k n,delta v (decode m x))=(2:ℚ)^k := by
  rw [PairShareDensity.partition]
  simp [delta]

def prepare (m : Fin n→Mask k) (v : Bits (Fin n)) : Law (Site k n) :=
  normalize (fun x=>delta v (decode m x))
    (fun x=>by by_cases h : decode m x=v <;> simp [delta,h])
    (by rw [total]; positivity)

theorem correct (m : Fin n→Mask k) (v : Bits (Fin n)) (x : Micro k n)
    (positive : 0<(prepare m v).mass x) : decode m x=v := by
  by_contra miss
  simp [prepare,normalize,delta,miss] at positive

theorem same_pairs (fit : k+n+1≤2^k) (v : Bits (Fin n)) :
    SamePairs (prepare (masks fit) v) (uniform (Site k n) ℚ) := by
  intro i j a b
  rw [prepare,normalized_pairs,uniform_pairs]
  apply PairShareDensity.probability _ _ (delta v) _ i j a b
  · exact (PairShareDensity.flat_data_iff _ v).mp (PairHiddenMasks.flat fit v)
  · rw [total]; positivity

/-- The labels on the k+n physical sites impose no encoder architecture in
this definition. Both the probability law and the public decoder are free. -/
def Feasible (k n : ℕ) : Prop :=
  ∃ (p : Bits (Fin n)→Law (Site k n)) (d : Micro k n→Bits (Fin n)),
    (∀v,SamePairs (p v) (uniform (Site k n) ℚ)) ∧ ∀v x,0<(p v).mass x → d x=v

theorem capacity (k n : ℕ) : Feasible k n ↔ k+n+1≤2^k := by
  constructor
  · rintro ⟨p,d,hidden,reads⟩
    have shapes := PairHiddenCapacity.packing n p hidden d reads
    have sizes : 2^n*(k+n+1)≤2^k*2^n := by simpa [Site,pow_add] using shapes
    rw [Nat.mul_comm (2^k)] at sizes
    exact Nat.le_of_mul_le_mul_left sizes (by positivity)
  · intro fit
    exact ⟨prepare (masks fit),decode (masks fit),same_pairs fit,correct _⟩

/-- Real weights in the lower bound, rational weights in the construction. -/
theorem hundred : Feasible 7 100 ∧ ∀(N : ℕ) (p : Bits (Fin 100)→Law (Fin N) ℝ)
    (d : Bits (Fin N)→Bits (Fin 100)),
    (∀v,SamePairs (p v) (uniform (Fin N) ℝ)) → (∀v x,0<(p v).mass x → d x=v) → 107≤N := by
  refine ⟨(capacity 7 100).mpr (by decide),?_⟩
  intro N p d hidden reads
  apply PairHiddenCapacity.hundred_lower
  simpa only [Fintype.card_fin] using PairHiddenCapacity.packing 100 p hidden d reads

end PhysicalPnp.PairHiddenOptimum
