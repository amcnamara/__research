import Std

namespace PermutedPrismFlags

-- A self-opposite flag d and the singletons s,t aimed at the other two positions.
theorem localLaw (d a b s t : Nat) :
    (d+a≤1 ∧ d+b≤1 ∧ a+b≤1 ∧ d≤a+b ∧ s≤d+a ∧ t≤d+b) ↔
    (d=0 ∧ a+b≤1 ∧ s≤a ∧ t≤b) := by omega

theorem orbitSum {α : Type} {ys xs : List α} (x : α → Nat)
    (h : ys.Perm xs) : (ys.map x).sum = (xs.map x).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem bounded {α : Type} (xs : List α) (x y : α → Nat)
    (h : ∀ i ∈ xs, x i ≤ y i) :
    (xs.map x).sum ≤ (xs.map y).sum ∧
    ((xs.map x).sum = (xs.map y).sum → ∀ i ∈ xs, x i = y i) := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨le,eq⟩ := ih ht
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons]
    exact ⟨by omega,fun _ => ⟨by omega,eq (by omega)⟩⟩

theorem equalOnEdges {α : Type} (xs : List α) (t : α → α) (x : α → Nat)
    (perm : (xs.map t).Perm xs) (step : ∀ i ∈ xs, x i ≤ x (t i)) :
    ∀ i ∈ xs, x i = x (t i) := by
  apply (bounded xs x (x ∘ t) step).2
  rw [← List.map_map]
  exact (orbitSum x perm).symm

-- The new pair u,v has one extension at either occupancy, and no weight of its own.
theorem duplicate (a b f g u v : Nat) :
    (a+b≤1 ∧ u+v≤1 ∧ a=u ∧ u=f ∧ b=v ∧ v=g) ↔
    (a+b≤1 ∧ a=f ∧ b=g ∧ u=a ∧ v=b) := by omega

#print axioms localLaw
#print axioms orbitSum
#print axioms bounded
#print axioms equalOnEdges
#print axioms duplicate

end PermutedPrismFlags
