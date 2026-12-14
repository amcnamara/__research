/- Conditioning a slot gives bivariate tests zero on the all-zero tail.
   This file certifies the one-affine-factor identity and majority step. -/
namespace ConditionedTripleCorner

def factor (a b x y : Bool) : Bool := true ^^ (b && x) ^^ (a && y)

theorem corner (f : Bool → Bool → Bool) (a b x y : Bool)
    (h0 : f false false = false) (h : f a b = true) :
    (factor a b x y && f x y) = ((x == a) && (y == b)) := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    first | rfl | (rw [h0]; rfl) | (rw [h]; rfl) | (rw [h0] at h; contradiction)

def vote (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem binaryClosure (f : Bool → Bool → Bool) (a b c d e g : Bool)
    (h₁ : f a b = false) (h₂ : f c d = false) (h₃ : f e g = false) :
    f (vote a c e) (vote b d g) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;>
    first | exact h₁ | exact h₂ | exact h₃

#print axioms corner
#print axioms binaryClosure
end ConditionedTripleCorner
