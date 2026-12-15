import Std

namespace CrossedRequest

inductive Colour where
 | zero | one | two
 deriving DecidableEq

open Colour

def rev : Colour → Colour
 | zero => two | one => zero | two => one
def forward : Colour → Colour
 | zero => one | one => two | two => zero
def swap : Colour → Colour
 | zero => zero | one => two | two => one

def hit (a b : Colour) : Nat := if a = b then 1 else 0

def balanced (common : Colour → Nat) (a b c x y z : Colour) :=
  ∀ j : Colour, common j + (hit j a + hit j b + hit j c) =
    common j + (hit j x + hit j y + hit j z)

theorem cancel (common : Colour → Nat) {a b c x y z : Colour}
    (h : balanced common a b c x y z) (j : Colour) :
    hit j a + hit j b + hit j c = hit j x + hit j y + hit j z :=
  Nat.add_left_cancel (h j)

theorem distinct (common : Colour → Nat) (u v : Colour)
    (h : balanced common one u v two (rev u) (swap v)) :
    u = two ∧ v = zero := by
  have h0 := cancel common h zero
  have h1 := cancel common h one
  cases u <;> cases v <;> simp [rev,swap,hit] at h0 h1 ⊢

theorem repeated (common : Colour → Nat) (u v : Colour)
    (h : balanced common two u v two (forward u) (swap v)) :
    u = one ∧ v = two := by
  have h0 := cancel common h zero
  have h1 := cancel common h one
  cases u <;> cases v <;> simp [forward,swap,hit] at h0 h1 ⊢

#print axioms CrossedRequest.distinct
#print axioms CrossedRequest.repeated
end CrossedRequest
