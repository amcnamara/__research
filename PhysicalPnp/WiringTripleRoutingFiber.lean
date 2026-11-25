import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.List.FinRange

/-! An executable cycle through the occurrences of each input name.
A one-occurrence name is fixed. Invariance under this one permutation
forces a value to be constant on every nonempty name fiber. -/
namespace PhysicalPnp.WiringTripleRouting

abbrev Color := Fin 3
abbrev Occ (m : ℕ) := Fin m × Color

def occurrences (m : ℕ) : List (Occ m) := (List.finRange (m*3)).map finProdFinEquiv.symm

@[simp] theorem occurs (o : Occ m) : o∈occurrences m :=
  List.mem_map.mpr ⟨finProdFinEquiv o,List.mem_finRange _,finProdFinEquiv.symm_apply_apply _⟩

theorem unique_occurrences (m : ℕ) : (occurrences m).Nodup :=
  (List.nodup_finRange (m*3)).map finProdFinEquiv.symm.injective

@[simp] theorem occurrence_count (m : ℕ) : (occurrences m).length=m*3 := by simp [occurrences]

def fiber [DecidableEq V] (name : Occ m→V) (v : V) :=
  (occurrences m).filter (fun o=>decide (name o=v))

@[simp] theorem mem_fiber [DecidableEq V] (name : Occ m→V) (v : V) (o : Occ m) :
    o∈fiber name v ↔ name o=v := by simp [fiber]

private theorem keeps [DecidableEq V] (name : Occ m→V) (v : V) (o : Occ m) :
    name ((fiber name v).formPerm o)=name o := by
  by_cases h : o∈fiber name v
  · exact ((mem_fiber ..).mp (List.formPerm_apply_mem_of_mem h)).trans ((mem_fiber ..).mp h).symm
  · rw [List.formPerm_apply_of_not_mem h]

private theorem keeps_inverse [DecidableEq V] (name : Occ m→V) (v : V) (o : Occ m) :
    name ((fiber name v).formPerm.symm o)=name o := by
  simpa using (keeps name v ((fiber name v).formPerm.symm o)).symm

def next [DecidableEq V] (name : Occ m→V) : Equiv.Perm (Occ m) where
  toFun o := (fiber name (name o)).formPerm o
  invFun o := (fiber name (name o)).formPerm.symm o
  left_inv o := by dsimp only;rw [keeps name (name o) o,Equiv.symm_apply_apply]
  right_inv o := by dsimp only;rw [keeps_inverse name (name o) o,Equiv.apply_symm_apply]

@[simp] theorem next_name [DecidableEq V] (name : Occ m→V) (o : Occ m) :
    name (next name o)=name o := keeps ..

theorem constant [DecidableEq V] (name : Occ m→V) (z : Occ m→Y)
    (along : ∀o,z (next name o)=z o) (a b : Occ m) (same : name a=name b) : z a=z b := by
  let G := fiber name (name a)
  let p := G.formPerm
  have member (o) : o∈G ↔ name o=name a := mem_fiber ..
  have each (o : Occ m) : z (p o)=z o := by
    by_cases h : o∈G
    · have step := along o
      change z ((fiber name (name o)).formPerm o)=z o at step
      simpa only [(member o).mp h] using step
    · rw [show p o=o from List.formPerm_apply_of_not_mem h]
  have invariant (k : ℕ) (o : Occ m) : z ((p^k) o)=z o := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,each,ih]
  have nodup : G.Nodup := (unique_occurrences m).filter _
  have cycle := nodup.isCycleOn_formPerm.2 ((member a).mpr rfl) ((member b).mpr same.symm)
  obtain ⟨k,hk⟩ := cycle.exists_nat_pow_eq
  exact (invariant k a).symm.trans (congrArg z hk)

end PhysicalPnp.WiringTripleRouting
