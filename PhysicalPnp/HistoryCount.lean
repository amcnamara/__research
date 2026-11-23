import PhysicalPnp.Verification
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Prod

namespace PhysicalPnp.Verification

/-- A cell address in a triangular history. Left addresses belong to its first row. -/
def Position : ℕ → Type
  | 0 => Fin 1
  | t + 1 => Fin (2 * (t + 1) + 1) ⊕ Position t

private def positionFintype : (t : ℕ) → Fintype (Position t)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | t + 1 => @instFintypeSum _ _ inferInstance (positionFintype t)

instance (t : ℕ) : Fintype (Position t) := positionFintype t

private def positionDecidableEq : (t : ℕ) → DecidableEq (Position t)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | t + 1 =>
    letI := positionDecidableEq t
    inferInstanceAs (DecidableEq (Fin (2 * (t + 1) + 1) ⊕ Position t))

instance (t : ℕ) : DecidableEq (Position t) := positionDecidableEq t

@[simp] theorem position_card (t : ℕ) : Fintype.card (Position t) = (t + 1) ^ 2 := by
  induction t with
  | zero => change Fintype.card (Fin 1) = _; simp
  | succ t ih =>
    change Fintype.card (Fin (2 * (t + 1) + 1) ⊕ Position t) = _
    rw [Fintype.card_sum, Fintype.card_fin, ih]
    ring

def windowValues (S : Type) (t : ℕ) : Window S t ≃ (Fin (2 * t + 1) → S) :=
  Equiv.vectorEquivFin S _

private def finishRow (S : Type) : History S 0 ≃ Window S 0 where
  toFun | .finish row => row
  invFun := .finish
  left_inv := fun h => by cases h; rfl
  right_inv := fun _ => rfl

private def splitRow (S : Type) (t : ℕ) : History S (t + 1) ≃ Window S (t + 1) × History S t where
  toFun | .earlier row rest => (row, rest)
  invFun := fun p => .earlier p.1 p.2
  left_inv := fun h => by cases h; rfl
  right_inv := fun _ => rfl

/-- Reading every cell gives a bijection with functions on the finite address set. -/
def historyValues (S : Type) : (t : ℕ) → History S t ≃ (Position t → S)
  | 0 => (finishRow S).trans (windowValues S 0)
  | t + 1 => (splitRow S t).trans <|
      ((windowValues S (t + 1)).prodCongr (historyValues S t)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _).symm

instance (S : Type) [Fintype S] (t : ℕ) : Fintype (History S t) :=
  Fintype.ofEquiv (Position t → S) (historyValues S t).symm

@[simp] theorem history_card (S : Type) [Fintype S] (t : ℕ) :
    Fintype.card (History S t) = Fintype.card S ^ ((t + 1) ^ 2) := by
  classical
  rw [Fintype.card_congr (historyValues S t), Fintype.card_fun, position_card]

end PhysicalPnp.Verification
