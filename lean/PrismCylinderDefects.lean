import Std

namespace PrismCylinderDefects

/-- Count phase mismatches on a paired horizontal or vertical bond. -/
def loss (a b c d p : Bool) : Nat :=
  if p then (a ^^ d).toNat + (b ^^ c).toNat
  else (a ^^ c).toNat + (b ^^ d).toNat

/-- When the first lane detects a twisted seam, switching saves both
mismatches if both rungs alternate, and has no effect otherwise. -/
theorem switch_gain : ∀ a b c d p : Bool, (a ^^ c ^^ p) = true →
    loss a b c d p = loss a b c d (!p) +
      (if a != b && c != d then 2 else 0) := by decide

/-- Swapping whole copies, without changing the internal labels of terminals. -/
def first (a b flip : Bool) := if flip then b else a

theorem both_swaps : ∀ a b c d p q : Bool,
    loss (first a b p) (first b a p) (first c d q) (first d c q) false =
    loss a b c d (p ^^ q) := by decide

/-- A fixed path of length s visits at most four edges at any cell.
Each defective cell pays for at most eight individual contacts. -/
theorem dead_contacts (s good bad : Nat) (h : s ≤ good + 4*bad) :
    2*s ≤ 2*good+8*bad := by omega

/-- After summing all paths the ratio bound is 4L/(9*4^(k+24)). -/
theorem strip_width (L k : Nat) (p : 1 ≤ L) (h : L ≤ 2^k) :
    2^40 * (4*L) < 9 * 4^(k+24) := by
  have h₁ : L ≤ 4^k := Nat.le_trans h (Nat.pow_le_pow_left (by decide) k)
  rw [Nat.pow_add]
  omega

/-- Multiplying one cylinder count by a root-vacancy weight can lose
a factor two. The calibration uses the first path count above threshold. -/
theorem calibration (A B C : Nat) (a : 2^40*A < 2*B)
    (c : C ≤ 2^17*A) : 2^16*C < B := by omega

/-- Both marker intervals retain a strict quarter separation after
sector contamination and the thermal allowance, each at most 2^-16. -/
theorem actual_separation :
    2*2^16*(60253-10232:Nat) > (2^16+8)*100000 := by decide

#print axioms switch_gain
#print axioms both_swaps
#print axioms dead_contacts
#print axioms strip_width
#print axioms calibration
#print axioms actual_separation

end PrismCylinderDefects
