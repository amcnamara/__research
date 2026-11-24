import PhysicalPnp.ClauseThermalPinGrid
import PhysicalPnp.ClauseOverlapCube
import PhysicalPnp.ClauseOverlapLadderShape

/-! A matched pair of raw ternary files proves that two pins do not suffice
for identification from the uniform conditional mean energy. Both pins,
their signs and even the set of measured pairs can be chosen arbitrarily.
Three pins reach a setting at which the SAT answers separate. -/
namespace PhysicalPnp.ClauseThermalPinTomography

open LocalReferenceSpin (Formula)
open ClauseOverlapCube (clause)
open EqualityChainCut (violations)
open private encoded_shape from PhysicalPnp.ClauseOverlapLadderShape

private def parityBlock (even : Bool) : Formula 3 :=
  (if even then [0,3,5,6] else [1,2,4,7]).map clause

def parityFile (yes : Bool) : Formula 3 := parityBlock true ++ parityBlock yes

theorem energy_control : ∀(yes : Bool) (x : Fin 3→Bool),violations (parityFile yes) x=
    if yes then (if (x 0 ^^ x 1 ^^ x 2) then 0 else 2) else 1 := by decide +kernel

theorem file_sat (yes : Bool) : HistoryCNF.BinarySAT (HistoryCNF.serialize (parityFile yes)) ↔ yes=true := by
  rw [HistoryCNF.serialize_sat_iff]
  constructor
  · rintro ⟨x,h⟩
    rw [←EqualityChainCut.zero_violations,energy_control] at h
    cases yes <;> simp_all
  · intro eq
    subst yes
    exact ⟨![true,false,false],by decide +kernel⟩

theorem control_shape (yes : Bool) : ClauseLinearProbe.Proper (parityFile yes) := by
  have facts : ∀(b : Bool) (j : Fin (parityFile b).length),
      (ClauseLinearProbe.names ((parityFile b).get j)).Nodup ∧ ((parityFile b).get j).length=3 := by decide +kernel
  intro c hc
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp hc
  exact eq ▸ facts yes j

set_option maxHeartbeats 2000000 in
/-- Every proper subset of the three sites returns exactly one violated
clause on average on both files. -/
theorem two_pins : ∀(yes : Bool) (s : Finset (Fin 3)) (a : Fin 3→Bool),
    s.card≤2 → observed (parityFile yes) s a=1 := by decide +kernel

theorem three_pins : observed (parityFile true) Finset.univ (![true,false,false])=0 ∧
    observed (parityFile false) Finset.univ (![true,false,false])=1 := by decide +kernel

theorem matched_shape : (HistoryCNF.serialize (parityFile false)).length=
    (HistoryCNF.serialize (parityFile true)).length ∧ (parityFile false).length=8 ∧ (parityFile true).length=8 := by
  constructor
  · rw [encoded_shape,encoded_shape]
    exact congrArg _ (show ClauseOverlapLadder.shape (parityFile false)=ClauseOverlapLadder.shape (parityFile true) by decide +kernel)
  · decide +kernel

end PhysicalPnp.ClauseThermalPinTomography
