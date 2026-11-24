import PhysicalPnp.TourSwitchSATSuccessor
import PhysicalPnp.TourSwitchPresentation

/-! Exact permutation equality as a single-cycle test on twice the square
of the original number of points. Each phase toggle marks a diagonal entry
of the permutation matrix. Conjugation transports that diagonal. -/
namespace PhysicalPnp.TourSwitchTarget

open Equiv Equiv.Perm TourSwitchLayers

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Site (n : ℕ) := Fin 2 × Cell n

def carry (p : Perm (Fin n)) : Perm (Site n) :=
  (Equiv.refl (Fin 2)).prodCongr ((Equiv.refl (Fin n)).prodCongr p)

@[simp] theorem carry_apply (p : Perm (Fin n)) (c : Fin 2) (i j : Fin n) :
    carry p (c,i,j) = (c,i,p j) := rfl

def action (n : ℕ) : Perm (Fin n) →* Perm (Site n) where
  toFun := carry
  map_one' := Equiv.ext (fun _ => rfl)
  map_mul' _ _ := Equiv.ext (fun _ => rfl)

private def markAt (c : Fin 2) (i j : Fin n) : Fin 2 :=
  if i = j then Equiv.swap 0 1 c else c

def mark (n : ℕ) : Perm (Site n) where
  toFun v := (markAt v.1 v.2.1 v.2.2,v.2)
  invFun v := (markAt v.1 v.2.1 v.2.2,v.2)
  left_inv := by rintro ⟨c,i,j⟩; by_cases h : i=j <;> simp [markAt,h]
  right_inv := by rintro ⟨c,i,j⟩; by_cases h : i=j <;> simp [markAt,h]

theorem mark_twice (n : ℕ) : mark n * mark n = 1 :=
  Equiv.ext (fun v => (mark n).left_inv v)

def nextCell (n : ℕ) : Perm (Cell n) :=
  (finProdFinEquiv : Cell n ≃ Fin (n*n)).symm.permCongr (finRotate (n*n))

def rotor (n : ℕ) : Perm (Site n) := lift ![1,nextCell n]

theorem rotor_cycle (n : ℕ) : (rotor n).IsCycleOn Set.univ := by
  rw [rotor,tour_iff,lap_list]
  simpa [List.ofFn_succ,runList,nextCell] using
    (TourSwitchPresentation.conjugate_tour (finProdFinEquiv : Cell n ≃ Fin (n*n)).symm
      (finRotate (n*n))).2 (TourSwitchSAT.rotation_cycle _)

/-- Apply the inverse data permutation, toggle the diagonal, undo the
data move, then compare with the fixed diagonal and advance the rotor. -/
def test (q : Perm (Fin n)) : Perm (Site n) :=
  rotor n * mark n * carry q * mark n * carry q⁻¹

theorem test_one (n : ℕ) : test (1 : Perm (Fin n)) = rotor n := by
  have id_ : carry (1 : Perm (Fin n)) = 1 := (action n).map_one
  simp [test,id_,mul_assoc,mark_twice]

/-- A mismatched image creates a fixed point in an otherwise nontrivial
space, an explicit obstruction to a full cycle. -/
theorem mismatch_fixed (q : Perm (Fin n)) (i : Fin n) (h : q i ≠ i) :
    test q (1,i,i) = (1,i,i) := by
  have ne : i ≠ q.symm i := fun eq => h (by simpa using congrArg q eq)
  have ne' : i ≠ q⁻¹ i := ne
  change rotor n ((mark n) (carry q ((mark n) (carry q⁻¹ (1,i,i))))) = _
  simp [mark,markAt,carry,Equiv.prodCongr_apply,ne',rotor,lift]

theorem test_iff (q : Perm (Fin n)) : (test q).IsCycleOn Set.univ ↔ q=1 := by
  constructor
  · intro single
    apply Equiv.ext
    intro i
    by_contra ne
    have fixed := mismatch_fixed q i ne
    have eq := (single.2 (Set.mem_univ (1,i,i)) (Set.mem_univ (0,i,i))).eq_of_left fixed
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst eq)
  · rintro rfl
    rw [test_one]
    exact rotor_cycle n

theorem target_iff (p goal : Perm (Fin n)) :
    (test (goal⁻¹ * p)).IsCycleOn Set.univ ↔ p=goal := by
  rw [test_iff]
  constructor
  · intro eq
    calc p = goal * (goal⁻¹ * p) := by simp
         _ = goal := by rw [eq,mul_one]
  · rintro rfl; simp

theorem site_count (n : ℕ) : Fintype.card (Site n) = 2*n^2 := by simp [Site,Cell,pow_two]

end PhysicalPnp.TourSwitchTarget
