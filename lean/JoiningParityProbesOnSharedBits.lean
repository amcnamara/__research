import Mathlib.Tactic

namespace SharedParityProbes

/- Each local trial extends every shared value. Common witnesses for a
   shared selector only need to work for one value per requested sign. -/
theorem satisfyEveryArm {I A X B : Type*}
    (base : I → A → X → Prop) (test : I → B → A → X → Prop)
    (full : ∀ i a, ∃ x, base i a x)
    (common : ∀ b, ∃ a, ∀ i, ∃ x, base i a x ∧ test i b a x) :
    (∀ a, ∃ w : I → X, ∀ i, base i a (w i)) ∧
    (∀ b, ∃ a, ∃ w : I → X, ∀ i, base i a (w i) ∧ test i b a (w i)) ∧
    (∀ i a x, base i a x → ∃ w : I → X, w i = x ∧ ∀ j, base j a (w j)) := by
  classical
  refine ⟨fun a => Classical.skolem.mp (fun i => full i a), ?_, ?_⟩
  · intro b
    obtain ⟨a, ha⟩ := common b
    exact ⟨a, Classical.skolem.mp ha⟩
  · intro i a x hx
    obtain ⟨w, hw⟩ := Classical.skolem.mp (fun j => full j a)
    refine ⟨Function.update w i x, Function.update_self _ _ _, ?_⟩
    intro j
    by_cases h : j = i
    · subst j
      simpa using hx
    · rw [Function.update_of_ne h]
      exact hw j

/- Positions in increasing bit order are a,b,x,y,r,s,i,v.
   An untouched copy has state 0. Pinning i to zero or one gives state 1 or 2.
   The affine rows are a+b+y and 1+a+b+x+r+s. -/
def localTrial (d : Fin 3) (p : Fin 4) (w : BitVec 8) : Bool :=
  let a := w.getLsbD 0
  let b := w.getLsbD 1
  let x := w.getLsbD 2
  let y := w.getLsbD 3
  let r := w.getLsbD 4
  let s := w.getLsbD 5
  let i := w.getLsbD 6
  let v := w.getLsbD 7
  (w.toNat % 4 == p.val) && ((a ^^ b) == y) && ((a ^^ b ^^ x ^^ r) != s) &&
    (d == 0 || (d == 1 && !i && y != s) || (d == 2 && i && a == s && y == v))

/- Tests 0,1,2,3 impose respectively a=0,a=1,b=0,b=1 and their arms. -/
def shared (j : Fin 4) (w : BitVec 8) : Bool :=
  let a := w.getLsbD 0
  let b := w.getLsbD 1
  let x := w.getLsbD 2
  let y := w.getLsbD 3
  let r := w.getLsbD 4
  let s := w.getLsbD 5
  let i := w.getLsbD 6
  let v := w.getLsbD 7
  if j == 0 then !a && i == v && x == v
  else if j == 1 then a && x == s && r == s
  else if j == 2 then !b && y == v && x == i && a == v && s == i && a != r
  else b && a == x && a != y && r == s

def one (d : Fin 3) (p : Fin 4) : BitVec 8 :=
  if d == 2 then ![68,237,202,99] p else ![32,9,10,35] p

def which (j : Fin 4) : Fin 4 := ![2,3,1,3] j

def both (d : Fin 3) (j : Fin 4) : BitVec 8 :=
  if d == 2 then ![222,119,237,119] j else ![10,55,137,55] j

theorem full : ∀ d p, localTrial d p (one d p) = true := by decide

theorem common : ∀ d j, localTrial d (which j) (both d j) = true ∧
    shared j (both d j) = true := by decide

theorem family {I : Type*} (d : I → Fin 3) :
    (∀ p, ∃ w : I → BitVec 8, ∀ i, localTrial (d i) p (w i) = true) ∧
    (∀ j, ∃ p, ∃ w : I → BitVec 8, ∀ i, localTrial (d i) p (w i) = true ∧
      shared j (w i) = true) ∧
    (∀ i p w, localTrial (d i) p w = true →
      ∃ f : I → BitVec 8, f i = w ∧ ∀ h, localTrial (d h) p (f h) = true) :=
  satisfyEveryArm (fun i p w => localTrial (d i) p w = true)
    (fun _ j _ w => shared j w = true)
    (fun i p => ⟨_, full (d i) p⟩)
    (fun j => ⟨which j, fun i => ⟨_, common (d i) j⟩⟩)

#print axioms full
#print axioms common
#print axioms family
end SharedParityProbes
