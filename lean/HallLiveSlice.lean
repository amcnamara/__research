import Std.Tactic

namespace HallLiveSlice

variable {I V W : Type}

/-- Each free coordinate has one constant half. The exception argument
needs a connecting half, not all pairwise intersections. -/
theorem oneException (coord : V → I → Bool) (value : V → W)
    (ext : ∀ u v, (∀ i, coord u i = coord v i) → u = v)
    (side : I → Bool)
    (flat : ∀ i u v, coord u i = side i → coord v i = side i → value u = value v)
    (hub : ∃ j, ∀ i, ∃ u, coord u i = side i ∧ coord u j = side j) :
    ∃ w, ∀ u v, value u ≠ w → value v ≠ w → u = v := by
  obtain ⟨j,meet⟩ := hub
  obtain ⟨a,_,ha⟩ := meet j
  have outside (u : V) (ne : value u ≠ value a) (i : I) : coord u i ≠ side i := by
    intro atSide
    obtain ⟨v,hv,hj⟩ := meet i
    exact ne ((flat i u v atSide hv).trans (flat j v a hj ha))
  refine ⟨value a, fun u v hu hv => ext u v (fun i => ?_)⟩
  have h := outside u hu i
  have g := outside v hv i
  revert h g
  cases coord u i <;> cases coord v i <;> cases side i <;> decide

/-- Height above the floor at the live anchor lets it transmit its
name to each nonconstant half before the common guard loss. -/
theorem flatHalf (k : Nat) (a : W) (p q : Bool → Nat)
    (before : Bool → W) (varies : Bool → Prop)
    (low : ∀ b, varies b → p b ≤ k)
    (live : ∀ b, p b ≤ k → before b = a)
    (guard : ∀ b, before b = a → q b < p b)
    (opposite : ∃ b, k ≤ q b) : ∃ b, ¬varies b := by
  obtain ⟨b,high⟩ := opposite
  refine ⟨b, fun h => ?_⟩
  have hp := low b h
  exact (Nat.not_lt_of_ge (Nat.le_trans hp high)) (guard b (live b hp))

/-- The same height argument works at the switch if the disabled test
is high. The unguarded parent lies above the test and live input. -/
theorem whenSwitch (k p q : Nat) (before sw : W)
    (varies : Prop) (low : varies → p ≤ k)
    (live : p ≤ k → before = sw)
    (lost : before = sw → q < p)
    (high : k ≤ q) : ¬varies := by
  intro h
  have cap := low h
  exact (Nat.not_lt_of_ge (Nat.le_trans cap high)) (lost (live cap))

/-- Different selected live answers force agreement on every
retained endpoint in the common two-coordinate slice. -/
theorem twoLive (k p : Nat) (u v x : W) (ne : u ≠ v)
    (first : p ≤ k → u = x) (second : p ≤ k → v = x)
    (labels : V → W) (uniform : k < p → ∀ i j, labels i = labels j) :
    ∀ i j, labels i = labels j := by
  apply uniform
  apply Nat.lt_of_not_ge
  intro cap
  exact ne ((first cap).trans (second cap).symm)

#print axioms oneException
#print axioms flatHalf
#print axioms whenSwitch
#print axioms twoLive
end HallLiveSlice
