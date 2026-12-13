import Std

/-! Site orientations from a family of partially observed lists.
A row fixes relative signs on its sites. Every connected component has
one remaining sign choice. -/
namespace SignsFromOverlappingTokenLists

variable {T I : Type}

structure Lists (T I : Type) where
  has : T → I → Prop
  value : T → I → Bool

def Compatible (g : Lists T I) (x : I → Bool) : Prop :=
  ∀ t i j, g.has t i → g.has t j →
    (x i ^^ x j) = (g.value t i ^^ g.value t j)

inductive Walk (g : Lists T I) (root : I) : I → Prop
  | here : Walk g root root
  | step {u v} (old : Walk g root u) (t : T)
      (left : g.has t u) (right : g.has t v) : Walk g root v

theorem along {g : Lists T I} {a b : I → Bool}
    (ha : Compatible g a) (hb : Compatible g b)
    {r i : I} (p : Walk g r i) :
    (a i ^^ b i) = (a r ^^ b r) := by
  induction p with
  | here => rfl
  | @step u v _ t left right ih =>
    have m := (ha t u v left right).trans (hb t u v left right).symm
    have h : (a v ^^ b v) = (a u ^^ b u) := by
      revert m
      cases a u <;> cases a v <;> cases b u <;> cases b v <;> decide
    exact h.trans ih

theorem atRoot {g : Lists T I} {a b : I → Bool}
    (ha : Compatible g a) (hb : Compatible g b)
    {r : I} (connected : ∀ i, Walk g r i) (same : a r = b r) : a = b := by
  funext i
  have h := along ha hb (connected i)
  rw [same, Bool.xor_self] at h
  revert h
  cases a i <;> cases b i <;> decide

theorem flips {g : Lists T I} {a : I → Bool}
    (ha : Compatible g a) (c : I → Bool)
    (constant : ∀ r i, Walk g r i → c i = c r) :
    Compatible g (fun i => a i ^^ c i) := by
  intro t i j hi hj
  change ((a i ^^ c i) ^^ (a j ^^ c j)) = _
  rw [constant i j (.step .here t hi hj), ← ha t i j hi hj]
  cases a i <;> cases a j <;> cases c i <;> decide

theorem endpoint {k w : Nat} (fixed mark : Bool) (lo : 15*k ≤ w)
    (hi : w ≤ 15*k + 13)
    (modThree : (w + fixed.toNat + mark.toNat) % 3 = 0)
    (modFive : (w + fixed.toNat + mark.toNat) % 5 = 0) :
    mark = fixed ∧ w = 15*k+13*fixed.toNat := by
  cases fixed <;> cases mark <;> simp at * <;> omega

#print axioms along
#print axioms atRoot
#print axioms flips
#print axioms endpoint
end SignsFromOverlappingTokenLists
