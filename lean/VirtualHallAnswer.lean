import Std.Tactic

/-!
At a binary prefix the last block is still full. A covered prefix either
already has height k or less, or it reads h and the puncture loses h.
-/
namespace VirtualHallAnswer

structure Entry (W : Type) where
  height : Nat
  answer : W

variable {W : Type}

def drops (x y : Entry W) := y.height ≤ x.height ∧
  (x.answer ≠ y.answer → y.height < x.height)

def paid (k : Nat) (h : W) (x : Entry W) :=
  x.height ≤ k ∨ x.answer = h

theorem same {k : Nat} {x y : Entry W} (step : drops x y)
    (upper : x.height ≤ k) (lower : k ≤ y.height) : x.answer = y.answer := by
  exact Classical.byContradiction fun ne =>
    Nat.not_lt_of_ge (Nat.le_trans upper lower) (step.2 ne)

theorem paidCorner {k : Nat} {h : W} {x v : Entry W} (cap : x.height ≤ k+1)
    (yes : paid k h x) (down : drops x v) (lost : v.answer ≠ h) :
    v.height ≤ k := by
  rcases yes with low | hit
  · exact Nat.le_trans down.1 low
  · have lt := down.2 fun eq => lost (eq.symm.trans hit)
    omega

/-- The common restriction r of two prefixes still has a full block.
An uncovered prefix and a paid one cannot both keep their reports at k+1. -/
theorem mixed {k : Nat} {h : W} {x y r : Entry W}
    (cap : x.height ≤ k+1) (cy : y.height ≤ k+1) (no : ¬ paid k h x) (yes : paid k h y)
    (left : drops x r) (right : drops y r) : r.height ≤ k := by
  rcases yes with low | hit
  · exact Nat.le_trans right.1 low
  · by_cases e : x.answer = r.answer
    · by_cases u : r.height ≤ k
      · exact u
      · have f := same (k := k+1) right cy (by omega)
        exact False.elim (no (Or.inr (e.trans (f.symm.trans hit))))
    · have := left.2 e
      omega

/-- A high test below an intersection of charged and uncharged prefixes
inherits the answer of the all-double prefix a. -/
theorem inherited {k : Nat} {h : W} {x y r a t : Entry W}
    (cx : x.height ≤ k+1) (cy : y.height ≤ k+1)
    (no : ¬ paid k h x) (yes : paid k h y)
    (left : drops x r) (right : drops y r)
    (base : drops r a) (test : drops r t)
    (floor : k ≤ a.height) (high : k ≤ t.height) : a.answer = t.answer := by
  have bound := mixed cx cy no yes left right
  exact (same base bound floor).symm.trans (same test bound high)

/-- Prefix entries and terminal entries over one nonempty face. The
index type P itself is the set of compatible extensions on that face. -/
theorem face {P : Type} (k : Nat) (h : W) (pre term : P → Entry W)
    (r : P → P → Entry W) (a t : Entry W)
    (cap : ∀ p, (pre p).height ≤ k+1)
    (puncture : ∀ p, drops (pre p) (term p))
    (lost : ∀ p, (term p).answer ≠ h)
    (through : ∀ p, drops (term p) t)
    (meet : ∀ x y, drops (pre x) (r x y) ∧ drops (pre y) (r x y) ∧
      drops (r x y) a ∧ drops (r x y) t)
    (floor : k ≤ a.height) (high : k ≤ t.height)
    (label : P → W)
    (actual : ∀ p, paid k h (pre p) → label p = (term p).answer)
    (virtual : ∀ p, ¬ paid k h (pre p) → label p = a.answer) :
    (∀ p q, label p = label q) ∧
      ((∃ y, paid k h (pre y)) → ∀ p, label p = t.answer) := by
  have cond : (∃ y, paid k h (pre y)) → ∀ p, label p = t.answer := by
    rintro ⟨y, hy⟩ p
    by_cases hp : paid k h (pre p)
    · exact (actual p hp).trans
        (same (through p) (paidCorner (cap p) hp (puncture p) (lost p)) high)
    · obtain ⟨l,u,b,v⟩ := meet p y
      exact (virtual p hp).trans (inherited (cap p) (cap y) hp hy l u b v floor high)
  refine ⟨?_,cond⟩
  intro p q
  by_cases ex : ∃ y, paid k h (pre y)
  · exact (cond ex p).trans (cond ex q).symm
  · exact (virtual p (fun hp => ex ⟨p,hp⟩)).trans
      (virtual q (fun hq => ex ⟨q,hq⟩)).symm

#print axioms paidCorner
#print axioms mixed
#print axioms inherited
#print axioms face

end VirtualHallAnswer
