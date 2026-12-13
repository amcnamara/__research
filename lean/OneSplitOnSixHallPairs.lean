import Std

/- One 3+3 split. The only assumptions are on the two partial slices,
   continuation to full completions, and a price-preserving local loss.
   In the new varying triple, coordinate r indexes the bit now drawn from i.
   The bit in the old charged block r is fixed to the vulnerable sign d. -/
namespace OneSplitOnSixHallPairs

abbrev Corner := Fin 3 → Bool

def puncture (v : Corner) (r : Fin 3) (d : Bool) : Corner :=
  fun k => if k = r then d else v k

variable {W : Type}

structure Half (f : Corner → Corner → W) (side : W → Bool) (b : Bool) where
  partialLevel : Corner → Nat
  name : Corner → W
  seven : ∀ excluded : Corner, ∃ u, u ≠ excluded ∧ 26 ≤ partialLevel u
  read : ∀ u v, 26 ≤ partialLevel u → f u v = name u
  loss : ∀ w, side w ≠ b → ∃ (r : Fin 3) (d : Bool), ∀ i : Fin 3, ∃ after : Corner → Nat,
    (∃ j, 26 ≤ after j) ∧
    (∀ u j : Corner, u i = j r → f u (puncture j r d) = w → after j < 26)

theorem sameSide {f : Corner → Corner → W} {side : W → Bool} {b : Bool}
    (H : Half f side b) (w : W)
    (shared : ∀ u, 26 ≤ H.partialLevel u → H.name u = w) :
    side w = b := by
  apply Classical.byContradiction
  intro wrong
  obtain ⟨x, _, px⟩ := H.seven (fun _ => false)
  obtain ⟨y, yx, py⟩ := H.seven x
  have someDiff : ∃ i, x i ≠ y i := by
    apply Classical.byContradiction
    intro none
    exact yx (funext fun i => Eq.symm (Classical.byContradiction fun h => none ⟨i,h⟩))
  obtain ⟨i,hi⟩ := someDiff
  obtain ⟨r,d,step⟩ := H.loss w wrong
  obtain ⟨after,⟨j,hj⟩,drop⟩ := step i
  have hit : x i = j r ∨ y i = j r := by
    revert hi
    cases x i <;> cases y i <;> cases j r <;> decide
  rcases hit with h|h
  · exact Nat.not_lt.mpr hj (drop x j h ((H.read _ _ px).trans (shared _ px)))
  · exact Nat.not_lt.mpr hj (drop y j h ((H.read _ _ py).trans (shared _ py)))

theorem noCap {f : Corner → Corner → W} {side : W → Bool}
    (A : Half f side false) (B : Half (fun v u => f u v) side true) : False := by
  obtain ⟨x,_,px⟩ := A.seven (fun _ => false)
  obtain ⟨y,_,py⟩ := B.seven (fun _ => false)
  have left := sameSide A (B.name y)
    (fun u hu => (A.read u y hu).symm.trans (B.read y u py))
  have right := sameSide B (B.name y)
    (fun v hv => (B.read v x hv).symm.trans ((A.read x v px).trans
      ((A.read x y px).symm.trans (B.read y x py))))
  exact Bool.false_ne_true (left.symm.trans right)

#print axioms noCap
end OneSplitOnSixHallPairs
