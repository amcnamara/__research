/-!
An exposed last step can be paid at zero cost after all other steps.
The application checks the component precedences separately.
-/
namespace ExposedTerminalPlaneShuffle

variable {α : Type} (price : List α → α → Nat)

def total (H : List α) : List α → Nat
  | [] => 0
  | a :: L => price H a + total (a :: H) L

def seen (H : List α) : List α → List α
  | [] => H
  | a :: L => seen (a :: H) L

def Grows :=
  ∀ (H K : List α), (∀ y, y ∈ H → y ∈ K) → ∀ a, price H a ≤ price K a

theorem skip (mono : Grows price) (H K T : List α)
    (sub : ∀ y, y ∈ H → y ∈ K) :
    total price H T ≤ total price K T := by
  induction T generalizing H K with
  | nil => exact Nat.le_refl _
  | cons a T ih =>
    apply Nat.add_le_add (mono H K sub a)
    apply ih
    intro y hy
    cases hy with
    | head => exact List.Mem.head _
    | tail _ t => exact List.Mem.tail _ (sub _ t)

theorem last (H T : List α) (a : α)
    (free : price (seen H T) a = 0) :
    total price H (T ++ [a]) = total price H T := by
  induction T generalizing H with
  | nil => exact congrArg (fun b => b + 0) free
  | cons b T ih =>
    change price H b + total price (b :: H) (T ++ [a]) =
           price H b + total price (b :: H) T
    exact congrArg (Nat.add (price H b)) (ih (b :: H) free)

theorem move (mono : Grows price) (H T : List α) (a : α)
    (free : price (seen H T) a = 0) :
    total price H (T ++ [a]) ≤ total price H (a :: T) := by
  rw [last price H T a free]
  exact Nat.le_trans (skip price mono H (a :: H) T
    (fun _ h => List.Mem.tail _ h)) (Nat.le_add_left _ _)

#print axioms skip
#print axioms last
#print axioms move
end ExposedTerminalPlaneShuffle
