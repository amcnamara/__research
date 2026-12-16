import SupportBudgetAssembly

/-!
A second placement proof. Demand is dyadic since source arrivals are
integral. Filling a whole side is possible by taking a largest remaining
term first. The argument also gives smaller deadlines for a sparse boundary.
-/

namespace CompactFusion.Budget

open Finset
open scoped Classical

variable {I : Type}

def mass (h : I → ℕ) (A : Finset I) := ∑ i ∈ A, 2 ^ h i

theorem mass_union (h : I → ℕ) (A B : Finset I) :
    mass h (A ∪ B) ≤ mass h A + mass h B := by
  unfold mass
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

theorem one_cost (h : I → ℕ) {A : Finset I} {i : I} (a : i ∈ A) :
    2 ^ h i + ((A.erase i : Finset I).card) ≤ mass h A := by
  unfold mass
  rw [← add_sum_erase _ _ a]
  have e : ((A.erase i).card) = ∑ _j ∈ A.erase i, (1 : ℕ) := by simp
  rw [e]
  exact Nat.add_le_add_left (sum_le_sum fun _ _ => Nat.pow_pos (by decide)) _

theorem fill (h : I → ℕ) (A : Finset I) (k : ℕ)
    (small : k ≤ mass h A) (divides : ∀ i ∈ A, 2 ^ h i ∣ k) :
    ∃ T ⊆ A, mass h T = k := by
  revert k
  refine Finset.strongInductionOn A ?_
  · intro A ih k small divides
    by_cases z : k = 0
    · exact ⟨∅,empty_subset _,by simp [mass,z]⟩
    have ne : A.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro e
      simp [mass,e,z] at small)
    obtain ⟨i,hi,mx⟩ := exists_max_image A h ne
    have d : 2 ^ h i ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero z) (divides _ hi)
    have cap : mass h A = 2 ^ h i + mass h (A.erase i) :=
      (add_sum_erase A (fun x => (2:ℕ)^h x) hi).symm
    have part (j) (hj : j ∈ A.erase i) : 2 ^ h j ∣ k - 2 ^ h i := by
      have e := (mem_erase.mp hj).2
      exact Nat.dvd_sub (divides j e) (pow_dvd_pow _ (mx _ e))
    obtain ⟨T,ht,w⟩ := ih _ (erase_ssubset hi) (k - 2 ^ h i) (by omega) part
    have dlt : i ∉ T := fun p => (mem_erase.mp (ht p)).1 rfl
    refine ⟨insert i T,insert_subset hi (ht.trans (erase_subset i A)),?_⟩
    unfold mass at *
    rw [sum_insert dlt,w]
    omega

theorem halve {h : I → ℕ} {A : Finset I} {d : ℕ} (many : 1 < A.card)
    (fits : mass h A ≤ 2 ^ (d+1)) :
    ∃ L ⊆ A, mass h L ≤ 2 ^ d ∧ mass h (A \ L) ≤ 2 ^ d := by
  rw [pow_succ] at fits
  by_cases all : mass h A ≤ 2 ^ d
  · exact ⟨A,Subset.refl _,all,by simp [mass]⟩
  have ok (i) (a : i ∈ A) : 2 ^ h i ∣ 2 ^ d := by
    refine pow_dvd_pow _ ?_
    by_contra! late
    have t := Nat.pow_le_pow_right (by decide : 0 < 2) late
    have u := one_cost h a
    rw [card_erase_of_mem a] at u
    rw [pow_succ] at t
    omega
  obtain ⟨L,e,m⟩ := fill h A (2 ^ d) (le_of_not_ge all) ok
  have tot : mass h (A \ L) + mass h L = mass h A := sum_sdiff e
  exact ⟨L,e,m.le,by omega⟩

namespace Net
variable {n : ℕ} (C : Net n)

theorem place_at (d : ℕ) (A : Finset C.I)
    (fits : mass C.G.depth A ≤ 2 ^ d) : C.Gathers A d := by
  induction d generalizing A with
  | zero =>
    by_cases z : A = ∅
    · subst A
      exact C.gathers_empty _
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr z
    have c := one_cost C.G.depth hi
    have p : 0 < 2 ^ C.G.depth i := Nat.pow_pos (by decide)
    rw [pow_zero] at fits
    have h : C.G.depth i ≤ 0 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [pow_zero]; omega)
    have m : A.erase i = ∅ := card_eq_zero.mp (by omega)
    rw [← insert_erase hi,m]
    exact (C.gathers_single i).weaken h
  | succ d ih =>
    by_cases z : A.card = 0
    · rw [card_eq_zero.mp z]
      exact C.gathers_empty _
    by_cases y : A.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp y
      refine (C.gathers_single i).weaken ?_
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      simpa [mass] using fits
    obtain ⟨L,e,l,r⟩ := halve (by omega) fits
    have out := (ih _ l).combine (ih _ r) (Nat.lt_succ_self d) (Nat.lt_succ_self d)
      disjoint_sdiff
    rwa [union_sdiff_of_subset e] at out

#print axioms place_at

end Net
end CompactFusion.Budget
