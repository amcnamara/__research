import PhysicalPnp.ClauseSyndromeReplica
import Mathlib.FieldTheory.Finite.Basic

/-! A prime number of copies preserves the single-copy count modulo that
prime at every target when the prime is odd. Thus one modular measurement
can use a much smaller alphabet than the exact replicated count. -/
namespace PhysicalPnp.ClauseSyndrome.Replica

open ClauseWalsh (character)
open scoped BigOperators

private theorem field_spectrum (p : ℕ) (cs : List (Cell r)) (t : Signal r) :
    (2:ZMod p)^r*(count cs t:ZMod p)=
      ∑x : Fin r→Bool,(character t x:ZMod p)*(spin cs x:ZMod p) := by
  have h:=congrArg (Int.castRingHom (ZMod p)) (spectrum cs t).symm
  simpa only [map_mul,map_pow,map_ofNat,map_sum,Int.coe_castRingHom,Int.cast_natCast] using h

theorem prime_residue (cs : List (Cell r)) (t : Signal r) (p : ℕ) (prime : Nat.Prime p)
    (odd : 2<p) : count (copies cs p) t % p=count cs t % p := by
  letI : Fact p.Prime:=⟨prime⟩
  have two : (2:ZMod p)≠0 := by
    change (↑(2:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact fun h=>Nat.not_le_of_lt odd (Nat.le_of_dvd (by decide) h)
  apply (ZMod.natCast_eq_natCast_iff' ..).mp
  apply mul_left_cancel₀ (pow_ne_zero r two)
  rw [field_spectrum,field_spectrum]
  apply Finset.sum_congr rfl
  intro x _
  rw [copies_spin,Int.cast_pow,ZMod.pow_card]

end PhysicalPnp.ClauseSyndrome.Replica
