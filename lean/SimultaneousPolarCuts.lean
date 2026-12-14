/- The common signed factor and all coordinates of a probe are kept together.
   Elements of V stand for affine forms. The probes read their linear parts. -/
namespace SimultaneousPolarCuts

variable {V I : Type}

def binary (add : V → V → V) (f : V → Bool) : Prop :=
  ∀ a b, f (add a b) = (f a ^^ f b)

def parity (f : V → Bool) : List V → Bool
  | [] => false
  | a :: tail => f a ^^ parity f tail

def partner (add : V → V → V) (a : V) : List V → V
  | [] => a
  | b :: tail => add (partner add a tail) b

theorem evaluate (add : V → V → V) (f : V → Bool) (hf : binary add f)
    (a : V) (others : List V) :
    f (partner add a others) = (f a ^^ parity f others) := by
  induction others with
  | nil => rw [partner, parity]; cases f a <;> rfl
  | cons b tail ih =>
    rw [partner, hf, ih, parity]
    cases f a <;> cases parity f tail <;> cases f b <;> rfl

theorem factor (add : V → V → V) (f : V → Bool) (hf : binary add f)
    (signedBit : Bool) (a : V) (others : List V) :
    (signedBit && f (partner add a others)) =
      ((signedBit && f a) ^^ parity (fun b => signedBit && f b) others) := by
  rw [evaluate add f hf]
  cases signedBit
  · have zero : parity (fun _ : V => false) others = false := by
      induction others with
      | nil => rfl
      | cons _ _ ih => rw [parity, ih]; rfl
    change false = (false ^^ parity (fun _ : V => false) others)
    rw [zero]
    rfl
  · rfl

theorem simultaneous (add : V → V → V) (d : I → V → Bool)
    (hd : ∀ i, binary add (d i)) (a : V) (others : List V)
    (matchesAll : ∀ i, d i a = parity (d i) others) :
    ∀ i, d i (partner add a others) = false := by
  intro i
  rw [evaluate add _ (hd i), matchesAll]
  cases parity (d i) others <;> rfl

theorem separated [DecidableEq V] (large outside : V → Prop) (zero : V) (d : I → V → Bool)
    (distinguish : ∀ x, large x → outside x → x ≠ zero → ∃ i, d i x = true)
    (x : V) (hx : large x) (hy : outside x)
    (cut : ∀ i, d i x = false) : x = zero := by
  by_cases ne : x = zero
  · exact ne
  · obtain ⟨i,h⟩ := distinguish x hx hy ne
    rw [cut i] at h
    contradiction

#print axioms evaluate
#print axioms factor
#print axioms simultaneous
#print axioms separated

end SimultaneousPolarCuts
