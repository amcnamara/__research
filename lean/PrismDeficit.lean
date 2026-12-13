import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace PrismDeficit

open Finset
variable {ι : Type*} [DecidableEq ι]

/-- C is the closed neighborhood map. -/
def legal (C : ι → Finset ι) (U : Finset ι) (k : ℕ) : Finset (Finset ι) :=
  (U.powersetCard k).filter fun S => ∀ i ∈ S, ∀ j ∈ S, j ∈ C i → j = i

theorem next (C : ι → Finset ι) (U : Finset ι) (D k : ℕ)
    (self : ∀ x ∈ U, x ∈ C x)
    (sym : ∀ x ∈ U, ∀ y ∈ U, x ∈ C y → y ∈ C x)
    (deg : ∀ x ∈ U, (C x).card ≤ D+1) :
    (legal C U k).card * (U.card - k*(D+1)) ≤
      (legal C U (k+1)).card * (k+1) := by
  apply card_mul_le_card_mul (fun S T : Finset ι => S ⊆ T)
  · intro S hS
    obtain ⟨h,good⟩ := mem_filter.mp hS
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    have bound : (S.biUnion C).card ≤ k*(D+1) := by
      calc
        _ ≤ ∑ x ∈ S, (C x).card := card_biUnion_le
        _ ≤ ∑ _ ∈ S, (D+1) := sum_le_sum (fun x hx => deg x (sub hx))
        _ = _ := by simp [sz]
    have spare (x : ι) (hx : x ∈ U \ S.biUnion C) :
        x ∈ U ∧ x ∉ S ∧ ∀ i ∈ S, x ∉ C i := by
      obtain ⟨xU,free⟩ := mem_sdiff.mp hx
      exact ⟨xU, fun h => free (mem_biUnion.mpr ⟨x,h,self x xU⟩),
        fun i hi h => free (mem_biUnion.mpr ⟨i,hi,h⟩)⟩
    refine le_trans (le_trans (Nat.sub_le_sub_left bound _) (le_card_sdiff _ _)) ?_
    apply card_le_card_of_injOn (fun x => insert x S)
    · intro x hx
      obtain ⟨xU,xS,free⟩ := spare x hx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset xU sub, by simp [xS,sz]⟩, ?_⟩, subset_insert _ _⟩
      intro i hi j hj hit
      rcases mem_insert.mp hi with hix | his <;> rcases mem_insert.mp hj with hjx | hjs
      · exact hjx.trans hix.symm
      · subst i
        exact (free j hjs (sym j (sub hjs) _ xU hit)).elim
      · subst j
        exact (free i his hit).elim
      · exact good i his j hjs hit
    · intro x hx y _ eq
      change insert x S = insert y S at eq
      have h : x ∈ insert y S := by rw [← eq]; exact mem_insert_self x S
      exact (mem_insert.mp h).resolve_right (spare x hx).2.1
  · intro T hT
    have sz := (mem_powersetCard.mp (mem_filter.mp hT).1).2
    calc
      _ ≤ (T.powersetCard k).card := card_le_card (by
        intro S hS
        obtain ⟨prev,sub⟩ := mem_filter.mp hS
        exact mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp (mem_filter.mp prev).1).2⟩)
      _ = _ := by rw [card_powersetCard,sz,Nat.choose_succ_self_right]

/-- Count distinct k-sets. Successive division by the number of possible
parents removes the k! factor from ordered sequences. -/
theorem falling (C : ι → Finset ι) (U : Finset ι) (D k : ℕ)
    (self : ∀ x ∈ U, x ∈ C x)
    (sym : ∀ x ∈ U, ∀ y ∈ U, x ∈ C y → y ∈ C x)
    (deg : ∀ x ∈ U, (C x).card ≤ D+1) :
    (∏ i ∈ range k, (U.card - i*(D+1))) ≤ (legal C U k).card * k.factorial := by
  induction k with
  | zero =>
    have h : (∅ : Finset ι) ∈ legal C U 0 := by simp [legal]
    simpa using card_pos.mpr (show (legal C U 0).Nonempty from ⟨_,h⟩)
  | succ k ih =>
    rw [prod_range_succ,Nat.factorial_succ]
    calc
      _ ≤ ((legal C U k).card * k.factorial) * (U.card - k*(D+1)) :=
        Nat.mul_le_mul_right _ ih
      _ = ((legal C U k).card * (U.card - k*(D+1))) * k.factorial := by ac_rfl
      _ ≤ ((legal C U (k+1)).card * (k+1)) * k.factorial :=
        Nat.mul_le_mul_right _ (next C U D k self sym deg)
      _ = _ := by ac_rfl

#print axioms next
#print axioms falling
end PrismDeficit
