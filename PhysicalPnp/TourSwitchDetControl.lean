import PhysicalPnp.TourSwitchDet

/-! Five loop-free vertices, two outgoing and two incoming arcs at every
vertex, and exactly two cycle covers. Their full relative permutation is a
single five-cycle. Treating this switch as an affine interpolation gives a
strictly positive cofactor although neither endpoint is a tour. -/
namespace PhysicalPnp.TourSwitchDet.Control

open scoped Matrix
open Equiv

def first : Perm (Fin 5) where
  toFun := ![1,0,3,4,2]
  invFun := ![1,0,4,2,3]
  left_inv := by decide
  right_inv := by decide

def second : Perm (Fin 5) where
  toFun := ![2,3,4,1,0]
  invFun := ![4,3,0,1,2]
  left_inv := by decide
  right_inv := by decide

def board (i j : Fin 5) := decide (j=first i ∨ j=second i)

theorem loop_free : ∀i,board i i=false := by decide

theorem two_each :
    (∀i : Fin 5,(Finset.univ.filter (fun j : Fin 5 => board i j=true)).card=2) ∧
      (∀j : Fin 5,(Finset.univ.filter (fun i : Fin 5 => board i j=true)).card=2) := by decide

private def selected (s : Fin 5 → Bool) (i : Fin 5) := if s i then second i else first i

set_option maxRecDepth 10000 in
private theorem consistent : ∀s : Fin 5 → Bool,
    (∀i j,selected s i=selected s j → i=j) → (∀i,selected s i=first i) ∨ (∀i,selected s i=second i) := by
  decide

theorem only_covers (p : Perm (Fin 5)) (valid : ∀i,board i (p i)=true) : p=first ∨ p=second := by
  let s (i : Fin 5) := decide (p i=second i)
  have lookup (i) : selected s i=p i := by
    by_cases eq : p i=second i
    · simp [s,selected,eq]
    · simpa [s,selected,eq] using ((of_decide_eq_true (valid i)).resolve_right eq).symm
  have inj (i j) (eq : selected s i=selected s j) : i=j := p.injective ((lookup i).symm.trans (eq.trans (lookup j)))
  rcases consistent s inj with h|h
  · exact Or.inl (Equiv.ext (fun i => (lookup i).symm.trans (h i)))
  · exact Or.inr (Equiv.ext (fun i => (lookup i).symm.trans (h i)))

def difference : Perm (Fin 5) := first⁻¹ * second

theorem one_long_switch : difference.IsCycleOn Set.univ := by
  apply (cycle_iff 0 difference).mpr
  have reach : ∀i : Fin 5, ∃k : Fin 5,(difference^k.val) i=0 := by decide
  intro i
  obtain ⟨k,hit⟩ := reach i
  exact ⟨k.val,by simpa only [Equiv.Perm.coe_pow] using hit⟩

private def away : Fin 4 ≃ Other (0 : Fin 5) where
  toFun i := ⟨i.succ,i.succ_ne_zero⟩
  invFun i := i.val.pred i.property
  left_inv i := Fin.pred_succ i
  right_inv i := Subtype.ext (Fin.succ_pred i.val i.property)

def midpoint : Matrix (Other (0:Fin 5)) (Other (0:Fin 5)) ℚ :=
  (1/2:ℚ) • (minor 0 first + minor 0 second)

private theorem compute (A : Matrix (Other (0 : Fin 5)) (Other (0 : Fin 5)) ℚ) :
    A.det = ∑ j : Fin 4, (-1)^(j:ℕ) * A (away 0) (away j) *
      ((A.submatrix away away).submatrix Fin.succ j.succAbove).det := by
  rw [←Matrix.det_submatrix_equiv_self away]
  exact Matrix.det_succ_row_zero _

set_option maxRecDepth 10000 in
theorem determinants : (minor 0 first).det=0 ∧ (minor 0 second).det=0 ∧ midpoint.det=7/16 := by
  simp only [compute,Matrix.det_fin_three,Fin.sum_univ_four]
  decide +kernel

theorem no_tour (p : Perm (Fin 5)) (valid : ∀i,board i (p i)=true) : ¬p.IsCycleOn Set.univ := by
  classical
  rintro tour
  have one : (minor 0 p).det=1 := by rw [cofactor_cycle,if_pos tour]
  rcases only_covers p valid with rfl|rfl
  · linarith only [determinants.1,one]
  · linarith only [determinants.2.1,one]

end PhysicalPnp.TourSwitchDet.Control
