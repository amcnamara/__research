import PhysicalPnp.IsingWitnessSearch

/-! Finite detector trials with arbitrary correlations across queries. The
number of opportunities for a readout fault is the actual ideal path length. -/

namespace PhysicalPnp.WitnessDetectorNoise

open WordExtensionSearch

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def faults (ideal : Query → Bool) (read : Ω → Query → Bool) (q : Query) : Finset Ω :=
  Finset.univ.filter fun s => read s q ≠ ideal q

def diverged (ideal : Query → Bool) (read : Ω → Query → Bool) (w : ℕ) : Finset Ω :=
  Finset.univ.filter fun s => seek (read s) w ≠ seek ideal w

theorem divergence_bound (ideal : Query → Bool) (read : Ω → Query → Bool) (w : ℕ) :
    (diverged ideal read w).card ≤
      ∑ q ∈ (seek ideal w).trace.toFinset, (faults ideal read q).card := by
  let path := (seek ideal w).trace.toFinset
  have sub : diverged ideal read w ⊆ path.biUnion (faults ideal read) := by
    intro s hs
    by_contra miss
    apply (Finset.mem_filter.mp hs).2 (seek_stable ideal (read s) w ?_)
    intro q hq
    by_contra different
    exact miss (Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,different⟩⟩)
  exact (Finset.card_le_card sub).trans Finset.card_biUnion_le

theorem uniform_bound (ideal : Query → Bool) (read : Ω → Query → Bool) (w E : ℕ)
    (calibration : ∀ q, Valid w q → (faults ideal read q).card ≤ E) :
    (diverged ideal read w).card ≤ (w+1)*E := by
  apply (divergence_bound ideal read w).trans
  calc
    _ ≤ ∑ _q ∈ (seek ideal w).trace.toFinset, E := by
      apply Finset.sum_le_sum
      exact fun q hq => calibration q (seek_valid ideal w q (List.mem_toFinset.mp hq))
    _ = (seek ideal w).trace.toFinset.card * E := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (((seek ideal w).trace.toFinset_card_le).trans_eq (seek_cost ideal w))

def missed (V : Machine) (x : Word) (w t : ℕ) (read : Ω → Query → Bool) : Finset Ω :=
  Finset.univ.filter fun s => (IsingWitnessSearch.recover V x w t (read s)).isNone

theorem missed_bound (V : Machine) (x : Word) (w t E : ℕ) (total : Thermal.TotalAt V x w t)
    (yes : Thermal.Accepts V x w t) (read : Ω → Query → Bool)
    (calibration : ∀ q, Valid w q → (faults (IsingWitnessSearch.ask V x w t) read q).card ≤ E) :
    (missed V x w t read).card ≤ (w+1)*E := by
  let ideal := IsingWitnessSearch.ask V x w t
  have hit := (IsingWitnessSearch.physical_success V x w t total).mpr yes
  have sub : missed V x w t read ⊆ diverged ideal read w := by
    intro s bad
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro same
    have no := (Finset.mem_filter.mp bad).2
    change (IsingWitnessSearch.check V x w t (seek (read s) w).result).isNone = true at no
    rw [same] at no
    change (IsingWitnessSearch.check V x w t (seek ideal w).result).isSome = true at hit
    cases h : IsingWitnessSearch.check V x w t (seek ideal w).result <;> simp_all
  exact (Finset.card_le_card sub).trans (uniform_bound ideal read w E calibration)

theorem two_thirds (V : Machine) (x : Word) (w t E : ℕ) (total : Thermal.TotalAt V x w t)
    (yes : Thermal.Accepts V x w t) (read : Ω → Query → Bool)
    (calibration : ∀ q, Valid w q → (faults (IsingWitnessSearch.ask V x w t) read q).card ≤ E)
    (rate : 3*((w+1)*E) ≤ Fintype.card Ω) :
    3*(missed V x w t read).card ≤ Fintype.card Ω :=
  (Nat.mul_le_mul_left 3 (missed_bound V x w t E total yes read calibration)).trans rate

end PhysicalPnp.WitnessDetectorNoise
