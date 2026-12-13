import Std

namespace IntersectionPrismGuard

abbrev Triple := Bool × Bool × Bool

def parity (x : Triple) := (x.1 ^^ x.2.1) ^^ x.2.2

def opposite (x : Triple) : Triple := (!x.1, !x.2.1, !x.2.2)

def weight (x y : Triple) : Nat :=
  match (x.1 ^^ y.1).toNat + (x.2.1 ^^ y.2.1).toNat + (x.2.2 ^^ y.2.2).toNat with
  | 0 => 0
  | 1 => 11
  | 2 => 25
  | _ => 42

def mass (x : Triple) : List Triple → Nat
  | [] => 1
  | y::ys => weight x y * mass x ys

def copies (x : Triple) : List Triple → Nat
  | [] => 0
  | y::ys => if y = opposite x then copies x ys + 1 else copies x ys

def others (x : Triple) : List Triple → Nat
  | [] => 0
  | y::ys => if y = opposite x then others x ys else others x ys + 1

theorem forbidden : ∀ x, weight x x = 0 := by
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem factor : ∀ x y, parity x ≠ parity y →
    weight x y = if y = opposite x then 42 else 11 := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem zeroIfPresent (x : Triple) (ys : List Triple) (h : x ∈ ys) : mass x ys = 0 := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    rw [mass]
    cases h with
    | head => rw [forbidden, Nat.zero_mul]
    | tail _ mem => rw [ih mem, Nat.mul_zero]

/- The arithmetic is local so the complete finite statement can be checked
   without the propositional extensionality used by library multiplication. -/
private theorem addAssoc (a b c : Nat) : (a+b)+c = a+(b+c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Nat.succ ih

private theorem mulAdd (a b c : Nat) : a*(b+c) = a*b+a*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a*(b+c)+a = a*b+(a*c+a)
    rw [ih, addAssoc]

private theorem mulAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a*b*c+a*b = a*(b*c+b)
    rw [ih, mulAdd]

theorem productPrice (x : Triple) (ys : List Triple)
    (h : ∀ y ∈ ys, parity x ≠ parity y) :
    mass x ys = 42 ^ copies x ys * 11 ^ others x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [mass, factor x y (h y (List.Mem.head _)),
      ih (fun z hz => h z (List.Mem.tail y hz)), copies, others]
    by_cases e : y = opposite x
    · rw [if_pos e, if_pos e, if_pos e, Nat.pow_succ, Nat.mul_comm _ 42, mulAssoc]
    · rw [if_neg e, if_neg e, if_neg e, Nat.pow_succ, Nat.mul_comm 11, mulAssoc]

/-- Repetitions are arbitrary. The target syndrome may have either sign. -/
theorem support (rhs : Bool) (ys : List Triple)
    (cover : ∀ y, y ∈ ys ↔ parity y ≠ rhs) (x : Triple) :
    0 < mass x ys ↔ parity x = rhs := by
  constructor
  · intro pos
    by_cases e : parity x = rhs
    · exact e
    · rw [zeroIfPresent x ys ((cover x).mpr e)] at pos
      exact False.elim ((Nat.lt_irrefl 0) pos)
  · intro e
    rw [productPrice x ys (fun y hy => fun same =>
      (cover y).mp hy (same.symm.trans e))]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

def extra : List Triple :=
  [(false,false,false),(false,true,true),(true,false,true),(true,true,false),(false,false,false)]

theorem repeated : ∀ x, mass x extra =
    if parity x then (if x = (true,true,true) then 2347884 else 614922) else 0 := by
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

#print axioms factor
#print axioms zeroIfPresent
#print axioms productPrice
#print axioms support
#print axioms repeated

end IntersectionPrismGuard
