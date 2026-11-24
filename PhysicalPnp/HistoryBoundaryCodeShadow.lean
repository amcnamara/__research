import PhysicalPnp.HistoryBoundaryCodeCapacity
import Mathlib.Data.Fintype.BigOperators

/-! Count the distinct patterns obtained by removing one active port from
a codeword. A one-error margin makes all of these patterns an antichain,
including patterns from different logical words. Complementing the code
gives the corresponding count for turning on one previously inactive port. -/
namespace PhysicalPnp.HistoryBoundaryCodeCapacity

variable {q b : ℕ}

private abbrev Erasures (code : Fin q → Cells b) :=
  (i : Fin q) × {a : Fin b // a ∈ code i}

private def erased (code : Fin q → Cells b) (p : Erasures code) : Cells b :=
  (code p.1).erase p.2.val

private theorem erasures_separated (code : Fin q → Cells b)
    (apart : ∀ i j, i ≠ j → 1 < ((code i) \ (code j)).card) :
    Separated (erased code) := by
  rintro ⟨i,a⟩ ⟨j,c⟩ sub
  change (code i).erase a.val ⊆ (code j).erase c.val at sub
  have same : i = j := by
    by_contra ne
    have diff : code i \ code j ⊆ {a.val} := by
      intro u hu
      obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp hu
      apply Finset.mem_singleton.mpr
      by_contra h
      exact outside (Finset.mem_erase.mp (sub (Finset.mem_erase.mpr ⟨h, inside⟩))).2
    have bound := Finset.card_le_card diff
    simp only [Finset.card_singleton] at bound
    exact Nat.not_le_of_lt (apart i j ne) bound
  subst j
  have samePort : c.val = a.val := by
    by_contra ne
    exact (Finset.mem_erase.mp (sub (Finset.mem_erase.mpr ⟨ne,c.property⟩))).1 rfl
  obtain rfl : a = c := Subtype.ext samePort.symm
  rfl

private theorem sum_weights (code : Fin q → Cells b)
    (apart : ∀ i j, i ≠ j → 1 < ((code i) \ (code j)).card) :
    ∑ i, (code i).card ≤ capacity b := by
  have fits := (capacity_iff (Erasures code) b).mp
    ⟨erased code, (universal_iff _).mpr (erasures_separated code apart)⟩
  simpa [Erasures, Fintype.card_sigma] using fits

/-- A numerical packing obstruction for a monotone code with directed
distance at least two in both directions between any two distinct states. -/
theorem shadow_bound (code : Fin q → Cells b)
    (apart : ∀ i j, i ≠ j → 1 < ((code i) \ (code j)).card) :
    q * b ≤ 2 * capacity b := by
  have complement (i j : Fin q) : (code i)ᶜ \ (code j)ᶜ = code j \ code i := by
    ext a
    simp [and_comm]
  have lower := sum_weights code apart
  have upper := sum_weights (fun i => (code i)ᶜ) (fun i j ne => by
    rw [complement]
    exact apart j i ne.symm)
  have total := add_le_add lower upper
  rw [← Finset.sum_add_distrib] at total
  simpa [Finset.card_add_card_compl, two_mul] using total

/-- With 100 independent logical bits, even one directed error forces at
least 110 physical ports if one increasing code must serve every readout. -/
theorem one_error_hundred_lower (code : Fin (2^100) → Cells b)
    (apart : ∀ i j, i ≠ j → 1 < ((code i) \ (code j)).card) : 110 ≤ b := by
  have sep : Separated code := by
    intro i j le
    by_contra ne
    have := apart i j ne
    simp [Finset.sdiff_eq_empty_iff_subset.mpr le] at this
  have logical := (capacity_iff (Fin (2^100)) b).mp ⟨code,(universal_iff _).mpr sep⟩
  rw [Fintype.card_fin] at logical
  have least := (coordinates_le (2^100) b).mpr logical
  rw [hundred_bits] at least
  by_contra small
  have width : b ≤ 109 := Nat.le_of_lt_succ (Nat.lt_of_not_ge small)
  have packed := (Nat.mul_le_mul_left (2^100) least).trans (shadow_bound code apart)
  have high := packed.trans (Nat.mul_le_mul_left 2 (capacity_mono width))
  have arithmetic : 2 * capacity 109 < 2^100 * 104 := by
    rw [capacity, Nat.choose_eq_fast_choose]
    decide
  exact Nat.not_le_of_lt arithmetic high

end PhysicalPnp.HistoryBoundaryCodeCapacity
