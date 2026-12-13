/- Two simultaneous passes on an affine space. Each tested form takes
   its value on the same point. A trigger can use any equal copy. -/
namespace PairPasses

variable {V W : Type}

def parity (a : V → W → Bool) (w : W) : List V → Bool
  | [] => false
  | i :: tail => a i w ^^ parity a w tail

theorem allOff (a : V → W → Bool) (w : W) (xs : List V)
    (h : ∀ x ∈ xs, a x w = false) : parity a w xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hz : a x w = false := h x (List.mem_cons_self)
    have ht := ih (fun y mem => h y (List.mem_cons_of_mem _ mem))
    rw [parity, hz, ht]
    rfl

def off (a : V → W → Bool) (e : V → V → Prop) (i : V) (w : W) : Prop :=
  ∀ x y, a x = a i → e x y → a y w = false

def pass (a : V → W → Bool) (e : V → V → Prop) (i j : V) : Prop :=
  i ≠ j ∧ ∀ w, a i w = true → a j w = true → off a e i w → off a e j w → False

def legal (a : V → W → Bool) (e : V → V → Prop) (w : W) : Prop :=
  ∀ i j, e i j → a i w = true → a j w = false

theorem preserve (a : V → W → Bool) (e : V → V → Prop)
    (w : W) (h : legal a e w) : legal a (pass a e) w := by
  intro i j hij hi
  have pos : ∀ v, a v w = true → off a e v w := by
    intro v hv x y hx edge
    exact h x y edge (by rw [hx]; exact hv)
  cases hj : a j w with
  | false => rfl
  | true => exact False.elim (hij.2 w hi hj (pos i hi) (pos j hj))

/-- Two record names are listed first in the block XOR. The graph
covers their pair or all remaining records by their combined neighborhoods. -/
theorem first (a : V → W → Bool) (e : V → V → Prop) (i j : V) (tail : List V)
    (sep : i ≠ j) (total : ∀ w, parity a w (i :: j :: tail) = true)
    (cover : e i j ∨ ∀ k ∈ tail, e i k ∨ e j k) : pass a e i j := by
  refine ⟨sep, ?_⟩
  intro w hi hj oi oj
  cases cover with
  | inl edge =>
    have bad := oi i j rfl edge
    rw [bad] at hj
    contradiction
  | inr touches =>
    have zero : ∀ k ∈ tail, a k w = false := by
      intro k hk
      cases touches k hk with
      | inl edge => exact oi i k rfl edge
      | inr edge => exact oj j k rfl edge
    have bad := total w
    have ht := allOff a w tail zero
    rw [parity, parity, hi, hj, ht] at bad
    contradiction

/-- The literal is the XOR of a list of other records. Apply first
to each such pair in order to discharge the recovered hypothesis. -/
theorem second (a : V → W → Bool) (e : V → V → Prop) (i l : V) (xs : List V)
    (sep : i ≠ l) (marginal : ∀ w, a l w = parity a w xs)
    (recovered : ∀ k ∈ xs, pass a e i k) : pass a (pass a e) i l := by
  refine ⟨sep, ?_⟩
  intro w _ hl oi _
  have hz := allOff a w xs (fun k hk => oi i k rfl (recovered k hk))
  rw [marginal w, hz] at hl
  contradiction

#print axioms allOff
#print axioms preserve
#print axioms first
#print axioms second
end PairPasses
