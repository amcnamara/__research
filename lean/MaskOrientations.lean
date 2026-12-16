/- Identities used at an individual mask gate. No SAT solver, field
   normalization or trust in an externally computed truth table is needed. -/
namespace MaskOrientations

def m (a b c : Bool) := (a && b) || (b && c) || (c && a)

theorem move :
    ∀ a b c u : Bool, m (a ^^ u) (b ^^ u) (c ^^ u) = (m a b c ^^ u) := by decide

theorem derivative :
    ∀ a b c i j k : Bool,
      m (a ^^ i) (b ^^ j) (c ^^ k) =
        (m a b c ^^ m i j k ^^ ((j ^^ k) && a) ^^ ((i ^^ k) && b) ^^ ((i ^^ j) && c)) :=
  by decide

theorem relative :
    ∀ p q r u v w z : Bool,
      (∀ a b c : Bool,
       m (a ^^ p) (b ^^ q) (c ^^ r) = (m (a ^^ u) (b ^^ v) (c ^^ w) ^^ z)) →
      (p ^^ q) = (u ^^ v) ∧ (q ^^ r) = (v ^^ w) := by decide

/-- The third input can be fixed. Opposite signs can still be read.
    Keeping the exact two signs distinguishes even the fixed value. -/
theorem fixedThird :
    ∀ p q u v i j z : Bool,
      (∀ a b : Bool, m (a ^^ p) (b ^^ q) i = (m (a ^^ u) (b ^^ v) j ^^ z)) →
      ((p ^^ q) = (u ^^ v)) ∧ i = (j ^^ p ^^ u) := by decide

def weight (f : Bool → Bool → Bool → Bool) : Nat :=
  [false,true].foldl (fun n a => [false,true].foldl (fun k b =>
    k + (f a b false).toNat + (f a b true).toNat) n) 0

theorem repeated :
    ∀ p q r z : Bool, weight (fun a b c =>
      m (a ^^ p) (b ^^ q) (c ^^ r) ^^ a ^^ z) ≠ 4 := by decide

theorem balanced :
    ∀ p q r z : Bool,
      weight (fun a b c => m (a ^^ p) (b ^^ q) (c ^^ r) ^^ z) = 4 := by decide

def test (a b c d : Bool) := m a b (c ^^ d)

theorem testMove :
    ∀ a b c d u : Bool, test (a ^^ u) (b ^^ u) (c ^^ u) (d ^^ u) =
      (test a b c d ^^ ((!(a ^^ b)) && u)) := by decide

theorem testRigidity :
    ∀ u z : Bool, (∀ a b c d : Bool,
      test (a ^^ u) (b ^^ u) (c ^^ u) (d ^^ u) = (test a b c d ^^ z)) →
      u = false ∧ z = false := by decide

theorem testExposed :
    ∀ u : Bool, (∀ v : Bool, test u u (v ^^ u) (v ^^ u) = u) ∧
      (∀ a : Bool, test u (!u) (a ^^ u) u = a) := by decide

#print axioms move
#print axioms derivative
#print axioms relative
#print axioms fixedThird
#print axioms repeated
#print axioms balanced
#print axioms testMove
#print axioms testRigidity
#print axioms testExposed

end MaskOrientations
