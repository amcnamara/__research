import Std

/-! Recovery of the tag from a symmetric determinant and the isolated
    cost coefficient for a chain. The determinant expansion and the
    probability of isolation are outside these finite identities. -/
namespace IsolatedMatchingSlot

theorem recover (z d a : Nat) :
    2*z % (2*d) = 2*a ↔ z % d = a := by
  rw [Nat.mul_mod_mul_left]
  omega

theorem lostWithoutDoubling : (2*1) % 2 = (2*0) % 2 ∧ 1 % 2 ≠ 0 % 2 := by decide

variable {M : Type}

structure Test (M : Type) where
  constant : Bool
  value : M → Nat

def tag (m : M) (t : Test M) :=
  decide (2*t.value m % 4 = 2*(!t.constant).toNat)

def bit (m : M) (t : Test M) :=
  decide ((t.value m + t.constant.toNat) % 2 = 1)

theorem affine (m : M) (t : Test M) : tag m t = bit m t := by
  unfold tag bit
  cases h : t.constant <;> simp [Bool.toNat] <;> omega

def coefficient (ms : List M) (inCell : M → Bool) (tests : List (Test M)) :=
  decide ((ms.filter fun m => tests.all (tag m) && inCell m).length % 2 = 1)

theorem isolated (ms : List M) (inCell : M → Bool) (m : M)
    (unique : ms.filter inCell = [m]) (tests : List (Test M)) :
    coefficient ms inCell tests = tests.all (bit m) := by
  have eq : tag m = bit m := funext (affine m)
  unfold coefficient
  rw [← List.filter_filter, unique, List.filter_cons, eq]
  cases tests.all (bit m) <;> rfl

def parity {A : Type} (f : A → Bool) : List A → Bool
  | [] => false
  | a :: l => xor (f a) (parity f l)

theorem readChain (ms : List M) (inCell : M → Bool) (m : M)
    (unique : ms.filter inCell = [m]) (slots : List (List (Test M))) :
    parity (coefficient ms inCell) slots =
      parity (fun tests => tests.all (bit m)) slots := by
  have eq : coefficient ms inCell = fun tests => tests.all (bit m) :=
    funext (isolated ms inCell m unique)
  rw [eq]

theorem twoSlotsCancel (ms : List M) (inCell : M → Bool) (line : List (Test M)) :
    parity (coefficient ms inCell) [line,line] = false := by
  simp [parity]

#print axioms recover
#print axioms affine
#print axioms isolated
#print axioms readChain
#print axioms twoSlotsCancel

end IsolatedMatchingSlot
