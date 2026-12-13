import ConditionedAffineCharacterGram

namespace NumberedDemandSwaps

/-- The named bit is the original demand XOR its unknown flip. -/
def named (flip bit : Bool) : Int := if bit == flip then 0 else 1

def orient (first flip : Bool) : Int := if first == flip then 1 else -1

/-- A row normalized to first coefficient one must have the indicated
coefficient on a second column if the two exchanged words extend.
The common contribution outside the two named columns can be arbitrary. -/
theorem swapped (q : Int) (prime : q = 3 ∨ q = 5)
    (first flip : Bool) (c rem : Int)
    (a : (rem + named first true + c * named flip false) % q = 0)
    (b : (rem + named first false + c * named flip true) % q = 0) :
    c % q = orient first flip % q := by
  rcases prime with rfl | rfl <;> cases first <;> cases flip <;>
    simp [named, orient] at * <;> omega

theorem agreement {ι : Type} (q : Int) (prime : q = 3 ∨ q = 5)
    (root : ι) (flip : ι → Bool) (c : ι → Int)
    (unit : c root = 1)
    (swap : ∀ i, i ≠ root → ∃ r : Int,
        (r + named (flip root) true + c i * named (flip i) false) % q = 0 ∧
        (r + named (flip root) false + c i * named (flip i) true) % q = 0)
    (i : ι) : c i % q = orient (flip root) (flip i) % q := by
  by_cases e : i = root
  · subst i
    simp [unit, orient]
  · obtain ⟨r, a, b⟩ := swap i e
    exact swapped q prime (flip root) (flip i) (c i) r a b

def amount (data : List (Bool × Bool)) : Int :=
  (data.map fun x => named false x.2).sum

def affine (first : Bool) (data : List (Bool × Bool)) : Int :=
  (data.map fun x => orient first x.1 * named x.1 x.2).sum

def shift (first : Bool) (data : List (Bool × Bool)) : Int :=
  (data.map fun x => named first x.1).sum

/-- Every complemented term adds one to the normalized right side. -/
theorem restored (first : Bool) (data : List (Bool × Bool)) :
    affine first data + shift first data =
      if first then (data.length : Int) - amount data else amount data := by
  induction data with
  | nil => simp [affine, shift, amount]
  | cons x xs ih =>
    obtain ⟨f, b⟩ := x
    cases first <;> cases f <;> cases b <;>
      simp [affine, shift, amount, named, orient] at * <;> omega

/-- The two field certificates use the same oriented trial integer v.
The range [k,k+13] is invariant under complementing all 2k+13 terms. -/
theorem aligned (k m b s v x y : Int) (first : Bool)
    (mult : k = 15*m) (bits : 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1)
    (range : k ≤ v ∧ v ≤ k+13)
    (three : b + s + (if first then 2*k+13-v else v) = 3*x)
    (five : b + s + (if first then 2*k+13-v else v) = 5*y) : b = s := by
  apply ConditionedAffineCharacterGram.opposite s b
    ((if first then 2*k+13-v else v)-k) (x-5*m) (y-3*m) bits
  · cases first <;> simp <;> omega
  · omega
  · omega

#print axioms swapped
#print axioms agreement
#print axioms restored
#print axioms aligned

end NumberedDemandSwaps
