import Std

/-!
Suppose an initialized vector is mapped by the written joint unitary U to y.
Let g be its accepting projection and Q = U Δ U† be the transported workspace
projection. In the two-slot case the success effect says 4 Qg = y for all
such inputs. This file checks the exact vector equality of the two reflections,
including the sign, without supplying any reflection about an unknown input.
The branch-channel argument establishing that effect is separate.
-/

namespace CrossingSlotWeights

variable {V : Type} [Add V] [Zero V]

structure AdditiveRules (V : Type) [Add V] [Zero V] where
  assoc : ∀ a b c : V, (a+b)+c = a+(b+c)
  comm : ∀ a b : V, a+b = b+a
  rightCancel : ∀ a b c : V, a+c = b+c → a = b
  zeroAdd : ∀ a : V, 0+a = a

def reflected (a weight b : V) : Prop := b+(weight+weight) = a

theorem quarter_reflections (R : AdditiveRules V) (Q : V → V)
    (linear : ∀ a b, Q (a+b) = Q a + Q b)
    (y g z out : V) (base : Q y = y)
    (quarter : (Q g+Q g)+(Q g+Q g) = y)
    (goodFlip : reflected y g z) (workspaceFlip : reflected z (Q z) out) :
    out+(g+g) = 0 := by
  have yz : Q z + (Q g + Q g) = y := by
    have h := congrArg Q goodFlip
    rw [linear, linear, base] at h
    exact h
  have zQ : Q z = Q g + Q g :=
    R.rightCancel _ _ _ (yz.trans quarter.symm)
  have flip : out + y = z := by
    unfold reflected at workspaceFlip
    rw [zQ, quarter] at workspaceFlip
    exact workspaceFlip
  apply R.rightCancel _ _ y
  calc
    (out + (g+g)) + y = out + ((g+g) + y) := R.assoc _ _ _
    _ = out + (y + (g+g)) := congrArg (out + ·) (R.comm _ _)
    _ = (out + y) + (g+g) := (R.assoc _ _ _).symm
    _ = z + (g+g) := by rw [flip]
    _ = y := goodFlip
    _ = 0+y := (R.zeroAdd _).symm

#print axioms quarter_reflections

end CrossingSlotWeights
