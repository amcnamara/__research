import Std.Tactic

namespace TranslatedThermalMass

def Sites : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Sites n

def shift : (n : Nat) → Sites n → Sites n → Sites n
  | 0, _, _ => ()
  | n+1, (a, x), (b, y) => (xor a b, shift n x y)

def total : (n : Nat) → (Sites n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => total n (fun x => f (false, x)) + total n (fun x => f (true, x))

private theorem totalAdd (n : Nat) (f h : Sites n → Nat) :
    total n (fun x => f x + h x) = total n f + total n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

private theorem timesTotal (n : Nat) (f : Sites n → Nat) (c : Nat) :
    total n (fun x => c * f x) = c * total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih, Nat.mul_add]

private theorem totalTimes (n : Nat) (f : Sites n → Nat) (c : Nat) :
    total n (fun x => f x * c) = total n f * c := by
  simpa only [Nat.mul_comm c] using timesTotal n f c

theorem sumShift (n : Nat) (g : Sites n) (f : Sites n → Nat) :
    total n (fun x => f (shift n g x)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, y⟩ := g
    have left := ih y (fun x => f (false, x))
    have right := ih y (fun x => f (true, x))
    cases b <;> simp [total, shift, left, right, Nat.add_comm]

private theorem interchange (n m : Nat) (f : Sites n → Sites m → Nat) :
    total n (fun x => total m (f x)) = total m (fun y => total n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, totalAdd]
    rw [ih (fun x y => f (false, x) y), ih (fun x y => f (true, x) y)]

/-- Clear the hot and cold denominators. Summing their translated mass over
all site gauges returns the product of the two original total masses. -/
theorem translatedTotal (n : Nat) (a w : Sites n → Nat) :
    total n (fun g => total n (fun x => a x * w (shift n x g))) =
      total n a * total n w := by
  rw [interchange]
  simp only [timesTotal, sumShift, totalTimes]

/-- If both the hot multiplicities and energies follow the same gauge, every
normalized endpoint numerator remains exactly its unshifted value. -/
theorem trackingMass (n : Nat) (a w : Sites n → Nat) (g : Sites n) :
    total n (fun x => a (shift n g x) * w (shift n g x)) =
      total n (fun x => a x * w x) :=
  sumShift n g (fun x => a x * w x)

#print axioms translatedTotal
#print axioms trackingMass

end TranslatedThermalMass
