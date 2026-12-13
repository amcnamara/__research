import Std

/-!
The groups are visited in cycle order, starting at the pool with thirteen
spare sites. Outgoing flow is the number of positive tokens sent to the
next pool. The terminal flow is zero, so the incoming argument at the
first pool consists only of the positive spare sites and the wrong mark.
-/
namespace ResiduesAroundTokenCycle

/-- For a non-root pool, x positive arrivals plus 15-y kept locally.
The negative flow is complementary at each cut. -/
theorem places (x y : Nat) (hx : x < 15) (hy : y < 15) :
    (15-y+x)+(15-(15-y)+(15-x)) = 30 ∧ 0 < 15-y+x ∧ 15-y+x < 30 := by
  omega

theorem first (y s : Nat) (hy : y < 15) (hs : s ≤ 13) :
    (15-y+s)+(15-(15-y)+15+(13-s)) = 43 ∧
    (15-y+s)+1 = 15+(s+1)-y := by
  omega

/-- A certificate for the residue at each step, closing at zero. -/
inductive Routing : Nat → List Nat → Prop where
  | done : Routing 0 []
  | send {i j d : Nat} {ds : List Nat} (out : j < 15)
      (change : (15+i-j)%15 = d%15) (next : Routing j ds) :
      Routing i (d :: ds)

theorem sum {i : Nat} {ds : List Nat} (h : Routing i ds) :
    ds.sum % 15 = i % 15 := by
  induction h with
  | done => rfl
  | send _ _ _ ih =>
    rw [List.sum_cons]
    omega

theorem fill (ds : List Nat) : Routing (ds.sum % 15) ds := by
  induction ds with
  | nil => exact .done
  | cons d ds ih =>
    apply Routing.send (j := ds.sum % 15) (by omega) _ ih
    rw [List.sum_cons]
    omega

theorem exactly (ds : List Nat) :
    (∃ s : Nat, s ≤ 13 ∧ Routing (s+1) ds) ↔ ds.sum % 15 ≠ 0 := by
  constructor
  · rintro ⟨s, hs, walk⟩
    have h := sum walk
    omega
  · intro h
    refine ⟨ds.sum % 15 - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ ds.sum % 15)]
    exact fill ds

#print axioms places
#print axioms first
#print axioms sum
#print axioms fill
#print axioms exactly
end ResiduesAroundTokenCycle
