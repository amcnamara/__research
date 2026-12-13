import RigidSiteSlope

namespace SlackDemandPivot

open RigidSiteSlope

/-- A start with enough signed imbalance straddles the two thresholds. -/
theorem ends (k d h r : Int) (hd : 0 ≤ d) (size : r = 2*k+d-1)
    (enough : 2*h-r ≥ d+1 ∨ r-2*h ≥ d+1) :
    (slope k d h = 2 ∧ slope k d (r-h) = 0) ∨
    (slope k d h = 0 ∧ slope k d (r-h) = 2) := by
  have u := slopeValues k d h hd
  have v := slopeValues k d (r-h) hd
  omega

theorem step (k d h : Int) (hd : 0 < d) :
    slope k d (h+1) = slope k d h ∨
    slope k d (h+1) = slope k d h - 1 := by
  unfold slope
  split <;> repeat first | split | omega

/-- At a crossing, reading both endpoints detects every remaining partner.
The second flip may change both slopes when d = 1. -/
theorem change (k d h : Int) (hd : 0 < d)
    (hj : slope k d h ≠ slope k d (h+1)) :
    slope k d (h+1) - slope k d h = -1 ∧
    (slope k d (h-1) - slope k d h = 0 ∨ slope k d (h-1) - slope k d h = 1) ∧
    (slope k d (h+2) - slope k d (h+1) = 0 ∨
     slope k d (h+2) - slope k d (h+1) = -1) := by
  have p := step k d h hd
  have a := step k d (h-1) hd
  have b := step k d (h+1) hd
  rw [show h-1+1 = h by omega] at a
  rw [show h+1+1 = h+2 by omega] at b
  omega

/-- A sign is acquired only from a nonzero observation.
u is the change to the oriented positive count, computed from the old weight. -/
theorem relative (flipPivot flipOther positive : Bool) (u v : Int)
    (direction : u = if flipOther = positive then 1 else -1)
    (observe : v = if flipPivot then u else -u) :
    ((if positive then v else -v) > 0 ↔ flipPivot = flipOther) := by
  subst u
  subst v
  cases positive <;> cases flipPivot <;> cases flipOther <;> decide

/-- All integer combinations in the new two-interval test at the marker.
A and B denote the excesses over the two multiples of fifteen. -/
theorem marker (a b sign trial : Int)
    (A : 0 ≤ a ∧ a ≤ 6) (B : 0 ≤ b ∧ b ≤ 1)
    (signing : sign = 0 ∨ sign = 1) (pin : trial = 0 ∨ trial = 1)
    (three : (a+b+sign+trial) % 3 = 0)
    (five : (a+2*b+sign+trial) % 5 = 0) :
    trial = sign ∧ a = 6*sign ∧ b = sign := by
  have fifteen : a + 7*b + sign + trial =
      15*(2*((a + 2*b + sign + trial) / 5) - (a+b+sign+trial) / 3) := by
    omega
  have limits : 0 ≤ a+7*b+sign+trial ∧ a+7*b+sign+trial ≤ 15 := by omega
  have tag : a+7*b+sign+trial = 0 ∨ a+7*b+sign+trial = 15 := by omega
  omega

#print axioms ends
#print axioms step
#print axioms change
#print axioms relative
#print axioms marker

end SlackDemandPivot
