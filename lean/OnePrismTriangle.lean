import Std

namespace OnePrismTriangle

-- Boundary indicators a,b,c and active suffix lengths x,y,z.
-- The length h signal needs all h external vacancies only when full.
-- clear k states whether the last k roots are vacant.
-- The middle L positions on the second path conflict with the third path.
def ok (h L : Nat) (clear : Nat → Prop) (a b c x y z : Nat) : Prop :=
  a+b+c ≤ 1 ∧ x ≤ h ∧ y ≤ L+2 ∧ z ≤ L ∧
  (a = 1 → x = h) ∧ (b = 1 → y = L+2) ∧ (c = 1 → z = L) ∧
  (0 < x → a+c = 1) ∧ (0 < y → b+c = 1) ∧ (0 < z → a+b = 1) ∧
  clear x ∧ (0 < y → y < L+2) ∧
  (∀ i, i < L → i+2 ≤ y → i+1 > z)

theorem modes {h L : Nat} (ph : 0 < h) (pl : 0 < L) (clear : Nat → Prop)
    (vac : clear 0) (a b c x y z : Nat) :
    ok h L clear a b c x y z ↔
      (a=0 ∧ b=0 ∧ c=0 ∧ x=0 ∧ y=0 ∧ z=0) ∨
      (a=1 ∧ b=0 ∧ c=0 ∧ x=h ∧ y=0 ∧ z≤L ∧ clear h) := by
  constructor
  · intro valid
    obtain ⟨atMost,_,_,_,_,_,_,_,_,_,yes,_,_⟩ := valid
    by_cases e : x=h
    · right
      exact ⟨by omega,by omega,by omega,e,by omega,by omega,e ▸ yes⟩
    · left
      omega
  · rintro (⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl,zle,covers⟩)
    · unfold ok
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
             by omega,by omega,by omega,vac,by omega,by omega⟩
    · unfold ok
      exact ⟨by omega,by omega,by omega,zle,by omega,by omega,by omega,
             by omega,by omega,by omega,covers,by omega,by omega⟩

theorem tap {h L : Nat} (ph : 0 < h) (pl : 0 < L) (clear : Nat → Prop)
    (vac : clear 0) (a b c x y z : Nat) (valid : ok h L clear a b c x y z) :
    (a = 1 ↔ x = h) ∧ (a = 0 ↔ x < h) := by
  have := (modes ph pl clear vac a b c x y z).mp valid
  omega

-- Odds at the probe root are at most 0.065 or at least 0.73.
-- Use all five choices 0,...,4. Clear denominators at the extreme points.
def A : Nat := 5*1000^5

theorem high : 1000*A > 784*(A + 1065^5) := by decide +kernel
theorem low : 1000*A < 244*(A + 1730^5) := by decide +kernel

theorem robust (n d m : Nat)
    (allow : 1000*n ≤ 1000*m + 251*d ∧ 1000*m ≤ 1000*n + 251*d) :
    (1000*n > 784*d → 1000*m > 505*d) ∧
    (1000*n < 244*d → 1000*m < 495*d) := by omega

#print axioms modes
#print axioms tap
#print axioms high
#print axioms low
#print axioms robust
end OnePrismTriangle
