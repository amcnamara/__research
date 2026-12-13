import Mathlib.Tactic

namespace GuardedHornProfiles
open Finset

/-- Doubled literal weights. A violation under all pair inequalities
    requires at least three half literals in that very row. -/
theorem three_halves {ι : Type} (row : Finset ι) (w : ι → ℕ)
    (cap : ∀ x ∈ row, w x ≤ 2)
    (pair : ∀ x ∈ row, ∀ y ∈ row, x ≠ y → w x + w y ≤ 2)
    (over : 2 < ∑ x ∈ row, w x) :
    3 ≤ (row.filter fun x => w x = 1).card := by
  by_cases h : ∃ x ∈ row, w x = 2
  · obtain ⟨x,hx,hw⟩ := h
    rw [sum_eq_single_of_mem x hx] at over
    · omega
    · intro y hy hne
      have := pair y hy x hx hne
      omega
  · push_neg at h
    have eq : ∀ x ∈ row, w x = if w x = 1 then 1 else 0 := by
      intro x hx
      have := cap x hx
      have := h x hx
      split <;> omega
    rw [sum_congr rfl eq, ← sum_filter] at over
    simpa using over

variable {α : Type} [DecidableEq α]

/-- A separate group of t negative private literals is free exactly
    on the clone edges without both endpoints selected. -/
def free (E : Finset (α × α)) (S : Finset α) :=
  E.filter (fun e => e.1 ∉ S ∨ e.2 ∉ S)

def mass (t : ℕ) (E : Finset (α × α)) (S : Finset α) :=
  (2^t)^(free E S).card

theorem increase (E : Finset (α × α)) (S : Finset α)
    {u v : α} (he : (u,v) ∈ E) (hu : u ∈ S) (hv : v ∈ S) :
    (free E S).card + 1 ≤ (free E (S.erase u)).card := by
  have h : insert (u,v) (free E S) ⊆ free E (S.erase u) := by
    intro e hh
    rcases mem_insert.mp hh with rfl | old
    · exact mem_filter.mpr ⟨he, Or.inl (by simp)⟩
    · obtain ⟨hin,hf⟩ := mem_filter.mp old
      exact mem_filter.mpr ⟨hin, hf.imp (fun h t => h (mem_erase.mp t).2)
        (fun h t => h (mem_erase.mp t).2)⟩
  have hn : (u,v) ∉ free E S := by simp [free,hu,hv]
  simpa only [card_insert_of_not_mem hn] using card_le_card h

theorem charge (t : ℕ) (V : Finset α) (E : Finset (α × α))
    {u v : α} (he : (u,v) ∈ E) :
    2^t * (∑ S ∈ V.powerset.filter (fun S => u ∈ S ∧ v ∈ S), mass t E S)
    ≤ ∑ S ∈ V.powerset, mass t E S := by
  let paid := V.powerset.filter (fun S => u ∈ S ∧ v ∈ S)
  let del := fun S : Finset α => S.erase u
  have inj : Set.InjOn del (paid : Set (Finset α)) := by
    intro S hS T hT h
    have hs : u ∈ S := (mem_filter.mp hS).2.1
    have ht : u ∈ T := (mem_filter.mp hT).2.1
    rw [← insert_erase hs, ← insert_erase ht]
    exact congrArg (insert u) h
  have sub : paid.image del ⊆ V.powerset := by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    exact mem_powerset.mpr ((erase_subset _ _).trans
      (mem_powerset.mp (mem_filter.mp hS).1))
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ S ∈ paid, mass t E (del S) := by
      apply sum_le_sum
      intro S hS
      obtain ⟨_,hu,hv⟩ := mem_filter.mp hS
      unfold mass del
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by positivity) (increase E S he hu hv)
    _ = ∑ X ∈ paid.image del, mass t E X := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset sub

theorem transfer (illegal small defaultHeat sampled : ℚ)
    (hi : illegal ≤ 1/64) (hs : small ≤ 1/32)
    (hd : defaultHeat ≤ 2/64)
    (ht : sampled ≥ 1 - illegal - small - defaultHeat - 1/4) :
    sampled ≥ 43/64 ∧ sampled > 2/3 := by
  constructor <;> linarith

#print axioms three_halves
#print axioms increase
#print axioms charge
#print axioms transfer
end GuardedHornProfiles
