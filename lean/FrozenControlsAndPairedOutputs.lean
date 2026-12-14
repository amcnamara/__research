import Std

namespace FrozenPairs

variable {m : Nat}

abbrev Word (m : Nat) := Fin m → Bool

def ordered (g : Fin m → Word m → Bool) : Prop :=
  ∀ i x y, (∀ j, i < j → x j = y j) → g i x = g i y

theorem backwards (x y : Word m)
    (step : ∀ i, (∀ j, i < j → x j = y j) → x i = y i) :
    ∀ i, x i = y i := by
  suffices h : ∀ d : Nat, ∀ i : Fin m, m ≤ i.val + d → x i = y i from
    fun i => h m i (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro i le
    exact False.elim (Nat.not_lt_of_le le i.isLt)
  | succ d ih =>
    intro i le
    apply step
    intro j later
    have eq : i.val + 1 + d = i.val + d.succ :=
      Nat.add_right_comm i.val 1 d
    rw [← eq] at le
    exact ih j (Nat.le_trans le (Nat.add_le_add_right later d))

private theorem recover (a b c : Bool) : xor a c = xor b c → a = b := by
  cases a <;> cases b <;> cases c <;> intro h <;> first | rfl | contradiction

theorem fixedSecondControls
    (g : Fin m → Word m → Bool) (ord : ordered g)
    (second : Fin m → Prop) [DecidablePred second] (z x y : Word m)
    (frozen : ∀ i, second i →
      x i = (z i && g i x) ∧ y i = (z i && g i y))
    (pairs : ∀ i, ¬ second i →
      ∃ j, i < j ∧ second j ∧ xor (x i) (x j) = xor (y i) (y j)) :
    ∀ i, x i = y i := by
  apply backwards
  intro i same
  by_cases hs : second i
  · exact (frozen i hs).1.trans ((congrArg (fun b => z i && b)
      (ord i x y same)).trans (frozen i hs).2.symm)
  · obtain ⟨j,hj,_,p⟩ := pairs i hs
    rw [same j hj] at p
    exact recover _ _ _ p

/- For a fixed physical first-copy vector, replay the same second controls.
   This inclusion does not assume that those controls remain conditionally fair. -/
theorem replay
    (g : Fin m → Word m → Bool) (ord : ordered g)
    (second : Fin m → Prop) [DecidablePred second] (z x y : Word m)
    (ambient : ∀ i, x i = (z i && g i x))
    (secondReplay : ∀ i, second i → y i = (z i && g i y))
    (physical : ∀ i, ¬ second i → x i = y i) :
    ∀ i, x i = y i := by
  apply backwards
  intro i same
  by_cases hs : second i
  · exact (ambient i).trans ((congrArg (fun b => z i && b)
      (ord i x y same)).trans (secondReplay i hs).symm)
  · exact physical i hs

#print axioms backwards
#print axioms fixedSecondControls
#print axioms replay

end FrozenPairs
