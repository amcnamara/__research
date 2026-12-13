import Std.Tactic

namespace HallVoteDepartures

variable {X W : Type}

/-- The four majority triples are arbitrary distinct profiles here.
    A last bit is free, and agreement on a bit opposite the orientation
    gives equality by the supplied floor law. -/
theorem outside (answer : X → Bool → W) (o : X) (b : Bool)
    (same : ∀ x y, answer x (!b) = answer y (!b))
    (side : ∀ x, x ≠ o → answer x b = answer x (!b)) :
    ∀ x z, (x, z) ≠ (o, b) → answer x z = answer o (!b) := by
  intro x z h
  by_cases hz : z = b
  · subst z
    have ne : x ≠ o := fun e => h (by rw [e])
    exact (side x ne).trans (same x o)
  · have hz' : z = !b := by cases z <;> cases b <;> simp_all
    rw [hz']
    exact same x o

/-- The common report cannot use the last bit's block. If it did,
    either pair of profiles away from the omitted triple forces
    the favorite for that value of the bit. -/
theorem last (answer : X → Bool → W) (o : X) (b : Bool)
    (same : ∀ x y, answer x (!b) = answer y (!b))
    (side : ∀ x, x ≠ o → answer x b = answer x (!b))
    (p q : X) (hp : p ≠ o) (hq : q ≠ o) (different : p ≠ q)
    (uses : W → Prop) (favorite : Bool → W)
    (apart : favorite false ≠ favorite true)
    (force : ∀ x y z w, x ≠ y → answer x z = w → answer y z = w →
      uses w → w = favorite z) :
    ¬ uses (answer o (!b)) := by
  intro used
  have eq := outside answer o b same side
  have both (z : Bool) : answer o (!b) = favorite z :=
    force p q z _ different (eq p z (fun e => hp (congrArg Prod.fst e)))
      (eq q z (fun e => hq (congrArg Prod.fst e))) used
  exact apart ((both false).symm.trans (both true))

#print axioms outside
#print axioms last
end HallVoteDepartures
