import PhysicalPnp.SharingCircleSize

/-! Numbering, raw files and modular shifts for rectangular exact-one circuits. -/
namespace PhysicalPnp.WiringRectangular

open SharingCircle

def width (j : ℕ) := 9*j+2
def height (j : ℕ) := 9*j+3
def count (j : ℕ) := width j*height j

/-- The ordinary rotation repeated `s` times, including empty circles. -/
def stride (n s : ℕ) : Order n := (rot n)^s

theorem stride_val (n s : ℕ) (i : Fin n) : (stride n s i).val=(i.val+s)%n := by
  cases n with
  | zero=>exact i.elim0
  | succ n=>
    have apply_shift (k : ℕ) : stride (n+1) k i=i+(k : Fin (n+1)) := by
      induction k with
      | zero=>simp [stride]
      | succ k ih=>
        change ((rot (n+1))^(k+1)) i=_
        rw [pow_succ',Equiv.Perm.mul_apply]
        change finRotate (n+1) (stride (n+1) k i)=_
        rw [finRotate_succ_apply,ih,Nat.cast_succ,add_assoc]
    rw [apply_shift,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]

/-- Every wire advances its numbered residue by the indicated displacement. -/
def Respects (d : ℕ) (σ : Order n) : Prop :=
  ∀ i, (σ i).val%3=(i.val+d)%3

theorem respects_stride (n s d : ℕ) (divides : 3∣n) (offset : s%3=d%3) :
    Respects d (stride n s) := by
  intro i
  rw [stride_val,Nat.mod_mod_of_dvd _ divides,Nat.add_mod i.val s,Nat.add_mod i.val d,offset]

theorem respects_rot (n : ℕ) (divides : 3∣n) : Respects 1 (rot n) := by
  simpa [stride] using respects_stride n 1 1 divides rfl

theorem count_eq (j : ℕ) : count j=9*(9*j^2+5*j)+6 := by
  unfold count width height;ring

theorem count_three (j : ℕ) : 3∣count j := by rw [count_eq];omega

theorem count_not_nine (j : ℕ) : ¬9∣count j := by rw [count_eq];omega

/-- The same physical successor is used on both inputs. Only the copy stride changes. -/
def file (j : ℕ) (yes : Bool) : Word :=
  word (rot (count j)) (stride (count j) (if yes then width j else height j))

theorem equal_length (j : ℕ) : (file j true).length=(file j false).length := same_length ..

theorem bits (j : ℕ) (b : Bool) : (file j b).length≤1+(2*(count j*4).size+3)*(39*count j) :=
  size ..

end PhysicalPnp.WiringRectangular
