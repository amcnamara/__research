import Std

/-! Arithmetic for disjoint matching sectors above the first prism floor. -/
namespace BoundedPrismExcess

/-- Counting edge ends gives the exact excess identity. An exceptional mixed
edge spends one local unit, even when its table has multiple minimizers. -/
theorem budget (half x e00 e01 e11 localCost raised h : Nat)
    (degrees : 3*x = e01 + 2*e11)
    (edges : 3*half = e00 + e01 + e11)
    (energy : h + x = half + e11 + localCost)
    (extra : raised ≤ localCost) :
    3*h = e00 + 2*e11 + 3*localCost ∧
    e00 + e11 + raised ≤ 3*h ∧ x ≤ half + e11 := by
  omega

/-- At level at most one a selected 11 edge would give a two-edge cut.
If no such cut exists, a forced equal center on a spare edge uses exactly
one unit and all other edges are mixed and locally optimal. -/
theorem forced_spare (e00 e11 localCost h : Nat)
    (count : 3*h = e00 + 2*e11 + 3*localCost)
    (cut : e00 + e11 ≠ 2)
    (center : e11 > 0 ∨ localCost ≥ 1)
    (level : h ≤ 1) :
    h = 1 ∧ e00 = 0 ∧ e11 = 0 ∧ localCost = 1 := by
  omega

def bits : List Int := [0,1]

def ornament (p a b c d e : Int) : Int :=
  2*(p*a + a*b + a*c + b*d + b*e + c*d + c*e + d*e) - (a+b+c+d+e)

def prices (p : Int) : List Int :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    bits.flatMap fun d => bits.map fun e => ornament p a b c d e

/-- Each five-site ornament is minimized at -2. The count is three when
its parent vanishes and one when its parent is occupied. -/
theorem ornament_counts :
    (prices 0).all (fun x => decide (-2 ≤ x)) = true ∧
    (prices 1).all (fun x => decide (-2 ≤ x)) = true ∧
    (prices 0).count (-2) = 3 ∧ (prices 1).count (-2) = 1 := by
  decide

def center (x y a b : Int) := 2*(x*a + a*b + y*b) - a - b

/-- The center costs are measured before adding both five-site minima. -/
theorem center_min (x y a b : Int) (hx : x ∈ bits) (hy : y ∈ bits)
    (ha : a ∈ bits) (hb : b ∈ bits) :
    -1 + x*y ≤ center x y a b ∧
    (center x y a b = -1 + x*y → (a = b ↔ x*y = 1)) ∧
    (x ≠ y → a = b → (center x y a b = 0 ↔ a = 0)) := by
  simp [bits] at hx hy ha hb
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

#print axioms budget
#print axioms forced_spare
#print axioms ornament_counts
#print axioms center_min
end BoundedPrismExcess
