import PhysicalPnp.CliquePaddingEquilibrium
import PhysicalPnp.WitnessIsolation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The logical partition multiplier of the activation-barrier construction
reduces to a one-dimensional binomial sum, even at nonzero temperature. -/

namespace PhysicalPnp.CliquePaddingSum

open CliquePaddingEquilibrium
open WitnessIsolation (Input asBits fromBits)

def side (u : Fin (2*k) → Bool) : Fin (2*k+1) → Bool := Fin.cases false u

def oneBlock {R : Type*} [CommSemiring R] (k : ℕ) (z : R) := ∑ u : Fin (2*k) → Bool, z^FerromagneticClique.walls (side u)

def byCount {R : Type*} [CommSemiring R] (k : ℕ) (z : R) :=
  ∑ j ∈ Finset.range (2*k+1), ((2*k).choose j : R)*z^(2*j*(2*k+1-j))

private def bitsets (d : ℕ) : Input d ≃ (Fin d → Bool) :=
  ⟨asBits,fromBits,WitnessIsolation.fromBits_asBits,WitnessIsolation.asBits_fromBits⟩

theorem side_cost (S : Input (2*k)) : FerromagneticClique.walls (side (asBits S)) =
    2*S.card*(2*k+1-S.card) := by
  rw [FerromagneticClique.walls_exact _ false]
  have dist : hammingDist (side (asBits S)) (fun _ => false) = S.card := by
    simp only [hammingDist,Finset.card_filter,Fin.sum_univ_succ,side,Fin.cases_zero,
      Fin.cases_succ,ne_eq,not_true_eq_false,if_false,zero_add]
    simp [asBits]
  rw [dist,Fintype.card_fin]

theorem oneBlock_eq {R : Type*} [CommSemiring R] (k : ℕ) (z : R) : oneBlock k z = byCount k z := by
  unfold oneBlock byCount
  rw [← (bitsets (2*k)).sum_comp (fun u => z^FerromagneticClique.walls (side u))]
  change (∑ S : Input (2*k), z^FerromagneticClique.walls (side (asBits S))) = _
  simp_rw [side_cost]
  let term (j : ℕ) := z^(2*j*(2*k+1-j))
  change (∑ S : Input (2*k), term S.card) = ∑ j ∈ Finset.range (2*k+1), _*term j
  rw [← Finset.powerset_univ,Finset.sum_powerset,Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_powersetCard j Finset.univ term]
  simp [nsmul_eq_mul]

private def sides (k : ℕ) : ((Fin (2*k) → Bool) × (Fin (2*k) → Bool)) ≃ Copies k where
  toFun v := fun (b,i) => if b then v.1 i else v.2 i
  invFun u := (fun i => u (true,i),fun i => u (false,i))
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by intro u; funext v; rcases v with ⟨b,i⟩; cases b <;> rfl

theorem multiplier {R : Type*} [CommSemiring R] (k : ℕ) (z : R) : (∑ u : Copies k, z^penalty k u) = (byCount k z)^2 := by
  rw [← oneBlock_eq, pow_two,← (sides k).sum_comp (fun u => z^penalty k u),Fintype.sum_prod_type]
  unfold oneBlock
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [penalty,Fintype.sum_bool,pow_add]
  rfl

theorem five_spin (z : ℝ) : byCount 2 z = 1+5*z^8+10*z^12 := by
  norm_num [byCount,Finset.sum_range_succ,Nat.choose]
  ring

end PhysicalPnp.CliquePaddingSum
