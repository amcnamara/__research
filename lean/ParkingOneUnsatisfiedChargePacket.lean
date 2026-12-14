import Std

namespace ParkingOneUnsatisfiedChargePacket

/-- Each adjacent pair sees opposite bits on its q links. The terminal
    dummy jump must send zero modulo q, so no final output bits are needed. -/
def wired (q a : Nat) : List Nat → Prop
  | [] => a % q = 0
  | x :: xs => ∃ j < q, (a+x+j)%q = 0 ∧ wired q (q-j) xs

theorem total (q a : Nat) (h : q = 3 ∨ q = 5) (xs : List Nat) :
    wired q a xs ↔ (a + xs.sum)%q = 0 := by
  induction xs generalizing a with
  | nil => simp [wired]
  | cons x xs ih =>
    rw [wired, List.sum_cons]
    constructor
    · rintro ⟨j,hj,hx,hs⟩
      have hrest := (ih (q-j)).mp hs
      rcases h with rfl | rfl <;> omega
    · intro hs
      refine ⟨xs.sum%q, ?_, ?_, (ih _).mpr ?_⟩ <;>
        rcases h with rfl | rfl <;> omega

/-- Any chosen position can absorb the entire defect. The same link bits
    then satisfy every other position with its original local charge. -/
theorem park (q x : Nat) (h : q = 3 ∨ q = 5) (pre post : List Nat) :
    ∃ d < q, wired q 0 (pre ++ ((x+d) :: post)) := by
  let s := pre.sum + x + post.sum
  refine ⟨(q - s%q)%q, ?_, (total q 0 h _).mpr ?_⟩
  · rcases h with rfl | rfl <;> omega
  · have split (ys zs : List Nat) : (ys ++ zs).sum = ys.sum + zs.sum := by
      induction ys with
      | nil => simp
      | cons t ts ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih, Nat.add_assoc]
    rw [split, List.sum_cons]
    unfold s
    rcases h with rfl | rfl <;> omega

#print axioms total
#print axioms park

end ParkingOneUnsatisfiedChargePacket
