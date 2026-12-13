import Std.Tactic

namespace ForcedHallLayerMeet

structure Point (W : Type) where
  h : Nat
  value : W

variable {W : Type}

def step (lo hi : Point W) :=
  lo.h ≤ hi.h ∧ (lo.value ≠ hi.value → lo.h < hi.h)

theorem same {x y : Point W} (h : step x y) (eq : y.h ≤ x.h) :
    x.value = y.value := by
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_ge eq (h.2 ne)

/-- In a mixed test r is the earlier prefix intersection, a is the
all-double prefix. Vertical moves go from enabled to disabled. -/
theorem virtualOff {k : Nat} {r r' a a' t' : Point W}
    (cap : r.h ≤ k+1) (early : k+1 ≤ a.h) (above : step a r)
    (offR : step r' r) (offA : step a' a)
    (lost : r'.value ≠ r.value) (floor : k ≤ a'.h)
    (agreement : step a' r') (test : step t' r') (high : k ≤ t'.h) :
    t'.value = a'.value ∧ a.h = k+1 ∧ a'.h = k := by
  have := offR.2 lost
  have hr := above.1
  have ha := agreement.1
  have hb := offA.1
  exact ⟨(same test (by omega)).trans (same agreement (by omega)).symm,
         by omega, by omega⟩

/-- Two distinct enabled cap-level ancestors plus one switched
ancestor's disabled reply force the lower answer in both layers. -/
theorem forced {k : Nat} {x y p t u : Point W}
    (xcap : x.h ≤ k+1) (ycap : y.h ≤ k+1) (pcap : p.h ≤ k)
    (tx : step t x) (ty : step t y) (up : step u p)
    (ut : step u t) (high : k ≤ u.h) (diff : x.value ≠ y.value) :
    t.h = k ∧ u.h = k ∧ t.value = p.value := by
  have lo : t.h ≤ k := by
    apply Nat.le_of_not_lt
    intro bigger
    exact diff ((same tx (by omega)).symm.trans (same ty (by omega)))
  have := ut.1
  exact ⟨by omega, by omega, (same ut (by omega)).symm.trans (same up (by omega))⟩

/-- Different tied reports need a lower common restriction. -/
theorem floorMeet {k : Nat} {x y m : Point W}
    (xc : x.h ≤ k+1) (yc : y.h ≤ k+1)
    (left : step m x) (right : step m y)
    (floor : k ≤ m.h) (different : x.value ≠ y.value) : m.h = k := by
  apply Nat.le_antisymm _ floor
  apply Nat.le_of_not_lt
  intro h
  exact different ((same left (by omega)).symm.trans (same right (by omega)))

#print axioms same
#print axioms virtualOff
#print axioms forced
#print axioms floorMeet
end ForcedHallLayerMeet
