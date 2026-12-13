import TranslatedPrismPackets

/-! A correctable phase at every possible disclosed word. A file without
the offset belongs to the public row space exactly when it is orthogonal
to every kernel vector. Any such test can be used here. -/

namespace OneCallerCharacter
open ShortParity TranslatedPrismPackets
variable {n : Nat} (p : Fin n) (h : Bool)

theorem involution (a : Mask n) : disclosed (disclosed a p h) p h = a := by
  cases h
  · rfl
  · simp only [disclosed, if_true, ← sx_assoc, sx_self, empty_sx]

def character (z w : Mask n) := dot z w ^^ (h && z p)

theorem unshifted (z w : Mask n) : character p h z w = dot z (disclosed w p h) := by
  rw [fileBit, Bool.xor_comm]
  rfl

variable (kernel : Mask n → Prop)
def legal (v : Mask n) := ∀ j, kernel j → dot j v = false

/-- Changing representatives must be harmless on the whole fiber.
For a malformed disclosure there is a change that flips the character. -/
theorem allRepresentatives (z w : Mask n) :
    legal kernel (disclosed w p h) ↔
      ∀ j, kernel j → character p h (sx z j) w = character p h z w := by
  constructor
  · intro ok j inside
    rw [unshifted, unshifted, dot_sx, ok j inside, Bool.xor_false]
  · intro full j inside
    have test := full j inside
    rw [unshifted, unshifted, dot_sx] at test
    cases a : dot z (disclosed w p h) <;> cases b : dot j (disclosed w p h) <;>
      simp_all only [Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false]

variable (test : Mask n → Bool)
def repaired (w : Mask n) :=
  if test (disclosed w p h) then w else disclosed emptyMask p h

theorem unchanged (base : Mask n) (ok : test base = true) :
    repaired p h test (disclosed base p h) = disclosed base p h := by
  simp [repaired, involution, ok]

theorem admissible (valid : ∀ v, test v = true → legal kernel v) (w : Mask n) :
    legal kernel (disclosed (repaired p h test w) p h) := by
  unfold repaired
  split
  · exact valid _ ‹_›
  · rw [involution]
    intro j _
    rw [dot_comm, dot_empty]

/-- No support premise is imposed on the actual basis word w. -/
theorem paired (valid : ∀ v, test v = true → legal kernel v) (w a e z : Mask n)
    (same : kernel (sx e z)) :
    let u := repaired p h test w
    (dot a u ^^ dot (sx a e) u ^^ character p h z u) = (h && e p) := by
  let u := repaired p h test w
  have eq := (allRepresentatives p h kernel e u).mp
    (admissible p h kernel test valid w) (sx e z) same
  rw [← sx_assoc, sx_self, empty_sx] at eq
  change (dot a u ^^ dot (sx a e) u ^^ character p h z u) = _
  rw [eq, dot_sx]
  unfold character
  cases dot a u <;> cases dot e u <;> cases h && e p <;> rfl

#print axioms involution
#print axioms allRepresentatives
#print axioms unchanged
#print axioms admissible
#print axioms paired
end OneCallerCharacter
