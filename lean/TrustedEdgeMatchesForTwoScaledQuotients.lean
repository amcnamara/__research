import Std

namespace TrustedEdgeMatchesForTwoScaledQuotients

/-- Numbers of labelled edges needed for the two types of joined graph. -/
def split (u w : Nat) := max (w-1) ((2*u+w-1)/3)
def worst (n : Nat) := if n ≤ 15 then 2*n/3 else max (n-13) ((n+12)/3)

/-- u universal vertices, w independent nonuniversal vertices.
    k marked universal pairs and h contacts. At most one isolated vertex
    per type. At most one degree-one universal on each labelled edge. -/
theorem lower {u w k h z a b : Nat}
    (outer : w ≤ h+1) (partition : u = z+a+b) (unused : z ≤ 1)
    (single : a ≤ k+h) (degree : a+2*b ≤ 2*k+h) :
    split u w ≤ k+h := by
  unfold split
  omega

theorem completeLower {n k z a b : Nat}
    (partition : n = z+a+b) (unused : z ≤ 1)
    (single : a ≤ k) (degree : a+2*b ≤ 2*k) :
    2*n/3 ≤ k := by omega

/-- Cover w-1 contacts and use triples of unused universal vertices.
    Two residual universals require one further edge. -/
theorem construction {u w : Nat} (hw : 2 ≤ w) :
    let t := w-1
    let left := u-t
    t + (2*(left/3) + if left%3 = 2 then 1 else 0) = split u w := by
  dsimp [split]
  split <;> omega

theorem clique (u : Nat) :
    2*(u/3) + (if u%3 = 2 then 1 else 0) = 2*u/3 := by
  split <;> omega

theorem upper {u w : Nat} (lo : 12 ≤ u) (hi : u ≤ 13) (hw : 2 ≤ w) :
    split u w ≤ worst (u+w) := by
  unfold split worst
  split <;> omega

theorem lastColor (w : Nat) (hw : 2 ≤ w) : 9 ≤ worst (14+w) := by
  unfold worst
  split <;> omega

theorem maximum {n : Nat} (hn : 16 ≤ n) :
    max (split 12 (n-12)) (split 13 (n-13)) = worst n := by
  unfold split worst
  split <;> omega

#print axioms lower
#print axioms completeLower
#print axioms construction
#print axioms clique
#print axioms upper
#print axioms lastColor
#print axioms maximum
end TrustedEdgeMatchesForTwoScaledQuotients
