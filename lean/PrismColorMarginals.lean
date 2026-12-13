import Std

/-!
An interface obtained by hiding one third-color check per touched three-cycle.
The first two endpoint partitions impose permutation matrices. The visible
third colors need only odd occupancy. The clean slots exclude a reversed
tag orientation even in a block that contains a hidden check.
-/
namespace PrismColorMarginals

inductive Slot where | a | b | c
open Slot
abbrev Triple := Bool × Bool × Bool
def get (t : Triple) : Slot → Bool
  | a => t.1
  | b => t.2.1
  | c => t.2.2
def one (x : Triple) := x.1.toNat + x.2.1.toNat + x.2.2.toNat = 1
def rot (x : Triple) : Triple := (x.2.2, x.1, x.2.1)
def endpoints (x u v : Triple) :=
  one x ∧ one u ∧ one v ∧
  one (x.1,u.1,v.1) ∧ one (x.2.1,u.2.1,v.2.1) ∧ one (x.2.2,u.2.2,v.2.2)
def need (u v : Triple) : Triple :=
  (!(u.2.2 ^^ v.2.1), !(u.1 ^^ v.2.2), !(u.2.1 ^^ v.1))
def oriented (x u v : Triple) :=
  u = rot x ∧ v = rot (rot x) ∧ need u v = x

theorem trit (x : Triple) (h : one x) :
    x = (true,false,false) ∨ x = (false,true,false) ∨ x = (false,false,true) := by
  obtain ⟨i,j,k⟩ := x
  revert h
  cases i <;> cases j <;> cases k <;> unfold one <;> decide

theorem required (x u v : Triple) (h : endpoints x u v) :
    oriented x u v ∨ need u v = (true,true,true) := by
  obtain ⟨e,f,g,s⟩ := h
  revert s
  rcases trit x e with rfl|rfl|rfl <;> rcases trit u f with rfl|rfl|rfl <;>
    rcases trit v g with rfl|rfl|rfl <;> unfold one oriented <;> decide

theorem separate (x : Triple) (h : one x) (i j : Slot)
    (p : get x i = true) (q : get x j = true) : i = j := by
  revert p q
  rcases trit x h with rfl|rfl|rfl <;> cases i <;> cases j <;>
    intro p q <;> first | rfl | contradiction

variable {I : Type}
abbrev Site (I : Type) := I × Slot
def atSite (x : I → Triple) (s : Site I) := get (x s.1) s.2
def clean (n : Site I → Site I) (hole : Site I → Prop) (s : Site I) :=
  ¬hole s ∧ ¬hole (n s) ∧ ¬hole (n (n s))

theorem projected (n : Site I → Site I) (hole : Site I → Prop) [dec : DecidablePred hole]
    (triple : ∀ s, n (n (n s)) = s)
    (apart : ∀ s, hole s → ¬hole (n s) ∧ ¬hole (n (n s)))
    (spare : ∀ i, ∃ j k, j ≠ k ∧ clean n hole (i,j) ∧ clean n hole (i,k))
    (x u v : I → Triple) (h : ∀ i, endpoints (x i) (u i) (v i)) :
    (∀ s, ¬hole s → atSite x (n s) = get (need (u s.1) (v s.1)) s.2) ↔
    (∀ i, oriented (x i) (u i) (v i)) ∧ (∀ s, atSite x (n s) = atSite x s) := by
  constructor
  · intro obs
    have up (s : Site I) (p : ¬hole s) (q : atSite x s = true) :
        atSite x (n s) = true := by
      rw [obs s p]
      rcases required _ _ _ (h s.1) with r|r
      · rw [r.2.2]
        exact q
      · rw [r]
        cases s.2 <;> rfl
    have stable (s : Site I) (p : clean n hole s) :
        get (need (u s.1) (v s.1)) s.2 = atSite x s := by
      rw [← obs s p.1]
      have same (p q : Bool) : (p = true ↔ q = true) → p = q := by
        cases p <;> cases q <;> decide
      apply same
      constructor
      · intro q
        have r := up _ p.2.2 (up _ p.2.1 q)
        rwa [triple] at r
      · exact up s p.1
    have allRows (i : I) : oriented (x i) (u i) (v i) := by
      rcases required _ _ _ (h i) with r|r
      · exact r
      · obtain ⟨j,k,ne,cj,ck⟩ := spare i
        have yes (pos : Slot) (ca : clean n hole (i,pos)) : get (x i) pos = true := by
          change atSite x (i,pos) = true
          rw [← stable _ ca]
          change get (need (u i) (v i)) pos = true
          rw [r]
          cases pos <;> rfl
        exact False.elim (ne (separate _ (h i).1 _ _ (yes j cj) (yes k ck)))
    have eq (s : Site I) (p : ¬hole s) : atSite x (n s) = atSite x s := by
      rw [obs s p, (allRows s.1).2.2]
      rfl
    refine ⟨allRows, fun s => ?_⟩
    rcases dec s with p|p
    · exact eq s p
    · have back := (eq _ (apart s p).2).trans (eq _ (apart s p).1)
      rw [triple] at back
      exact back.symm
  · rintro ⟨orient,eq⟩ s _
    rw [eq, (orient s.1).2.2]
    rfl

#print axioms separate
#print axioms required
#print axioms projected

end PrismColorMarginals
