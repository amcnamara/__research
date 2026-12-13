import Std

/- Count conditional events on 225 equally weighted atoms. The vertex
   probabilities live over 9 or 25 atoms, a single edge over 3 or 5. -/
namespace UnmatedShiftEvents

def mass (p : Nat) : Prop := p=0 ∨ p=9 ∨ p=27 ∨ p=117 ∨ p=25 ∨ p=75 ∨ p=45 ∨ p=135 ∨ p=150 ∨ p=180

theorem paritySeparation {p q z : Nat} (h : p+q=45+2*z) : (p%2=1 ∧ q%2=0) ∨ (p%2=0 ∧ q%2=1) := by
  omega

theorem wrongSide {p : Nat} (h : mass p) : p ≠ 2*45 ∧ p*25 ≠ 8*225 := by
  unfold mass at h
  omega

theorem singleSide {p q : Nat} (h : mass p) (k : mass q) (t : p+q=225) : (p=45 ∨ p=75) ∨ (q=45 ∨ q=75) := by
  unfold mass at h k
  omega

theorem activeHalf {a b p q : Nat} (ha : mass a) (hb : mass b)
    (hs : a + b = 225) (h : p = q)
    (h₁ : a = p ∨ a = 0 ∨ p = 0)
    (h₂ : b = q ∨ b = 0 ∨ q = 0) : p = 0 := by
  unfold mass at ha hb
  omega

theorem weightThirteen {k b c x : Nat}
    (bound : k ≤ x) (top : x ≤ k+13)
    (kp : k % 15 = 0) (hb : b ≤ 1) (hc : c ≤ 1)
    (h3 : (x+b+c)%3 = 0) (h5 : (x+b+c)%5 = 0) :
    b = c ∧ (x = k ∨ x = k+13) := by
  omega

end UnmatedShiftEvents
