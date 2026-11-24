import PhysicalPnp.TourSwitchCutParity
import PhysicalPnp.TourSwitchThree
import PhysicalPnp.TourSwitchRegularizationRun
import PhysicalPnp.TourSwitchRawBranch

/-! The nine-bit loop-free directed triangle has two successor covers.
Each cover is a Hamiltonian cycle and contributes one consistent rooted
cut, so the parity over the two covers vanishes. -/
namespace PhysicalPnp.TourSwitchCutParity.Control

open Equiv
open TourSwitchParse (Matrix Cover)
open TourSwitchWord (encode)

abbrev triangle : Matrix 3 := TourSwitchRegularization.yesBoard
def word : Word := encode triangle

theorem spelling : word=[false,true,true,true,false,true,true,true,false] := by decide

/-- Enumerate every legal successor permutation of the input matrix once. -/
def legal (A : Matrix n) : Finset (Perm (Fin n)) :=
  Finset.univ.filter (fun p=>∀ i, A i (p i)=true)

@[simp] theorem mem_legal (A : Matrix n) (p : Perm (Fin n)) : p∈legal A ↔ Cover A p := by
  simp [legal,Cover]

/-- Sum the parity of consistent rooted cuts over all legal covers. -/
def cutSum (A : Matrix (n+1)) : ZMod 2 :=
  ∑ p ∈ legal A, ∑ c : Color n, weight p c

private theorem deranged (p : Perm (Fin 3)) : Cover triangle p ↔ ∀ i, p i≠i :=
  ⟨fun ok i same => of_decide_eq_true (ok i) same.symm,fun ok i => decide_eq_true (ok i).symm⟩

theorem triangle_covers : legal triangle={finRotate 3,(finRotate 3)⁻¹} := by
  ext p
  rw [mem_legal,deranged,Finset.mem_insert,Finset.mem_singleton]
  simpa only [TourSwitchThree.first,TourSwitchThree.second,one_mul,Equiv.Perm.one_apply] using
    TourSwitchThree.alternatives 1 p

theorem distinct : finRotate 3 ≠ (finRotate 3)⁻¹ := by decide

theorem two_covers : (legal triangle).card=2 := by
  rw [triangle_covers,Finset.card_pair distinct]

theorem every_cover_tours (p : Perm (Fin 3)) (allowed : p∈legal triangle) : p.IsCycleOn Set.univ :=
  (TourSwitchThree.moves_iff p).1 (decide_eq_true ((deranged p).mp ((mem_legal triangle p).mp allowed)))

theorem cancels : cutSum triangle=0 := by
  classical
  have clockwise := every_cover_tours (finRotate 3) (by simp only [triangle_covers,Finset.mem_insert_self])
  have counter := every_cover_tours ((finRotate 3)⁻¹) (by simp [triangle_covers])
  rw [cutSum,triangle_covers,Finset.sum_pair distinct,tour_parity,tour_parity,if_pos clockwise,if_pos counter]
  exact CharTwo.add_self_eq_zero (1 : ZMod 2)

theorem raw_counterexample :
    (TourSwitchRawBranch.solve word).isSome=true ∧
    TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix 3 word) ∧
    cutSum (TourSwitchParse.matrix 3 word)=0 := by
  simp only [word,TourSwitchRawBranch.solve_encode,TourSwitchWord.matrix_encode]
  exact ⟨⟨TourSwitchRegularization.yes_regular,TourSwitchRegularization.yes_tour⟩,
    TourSwitchRegularization.yes_tour,cancels⟩

end PhysicalPnp.TourSwitchCutParity.Control
