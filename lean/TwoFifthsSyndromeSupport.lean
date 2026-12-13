import Std

/-! Arithmetic and four-way deletion at two unpinned syndrome positions.
All probabilities are multiplied by a common positive integer denominator.
The reduction supplies the letter costs and converts the measured frequencies
to the stated one-event inequalities. -/

namespace TwoFifthsSyndromeSupport

/-- The one activated block can pay for its translated mate. A double
activation, an absent-label activation or three marked blocks cannot fit
the respective budget. The selection bound one eighth covers the finite test. -/
theorem costs (L D T fee heavy light : Nat)
    (large : 16 ≤ L) (helpers : 12*D < L) (delay : 16*T = 9*L + 16*D)
    (premium : 3*fee = L) (paid : 21*L ≤ 64*heavy) (cheap : 8*light ≤ L) :
    fee + light + D + 1 ≤ T ∧ T < 2*fee ∧ T < fee + heavy ∧
      2*T < 3*(fee + heavy) := by
  omega

/-- Ternary total patterns. Functions use the order of the three source blocks. -/
theorem oneControl (a b c : Bool) (one : a.toNat + b.toNat + c.toNat ≤ 1) :
    (((a ^^ c) = false ∧ (b ^^ c) = false) ↔ (a = false ∧ b = false ∧ c = false)) ∧
    (((a ^^ c) = true ∧ (b ^^ c) = false) ↔ a = true) ∧
    (((a ^^ c) = false ∧ (b ^^ c) = true) ↔ b = true) ∧
    (((a ^^ c) = true ∧ (b ^^ c) = true) ↔ c = true) := by
  cases a <;> cases b <;> cases c <;> revert one <;> decide

theorem excludedPair (d a b c r e : Nat) (total : r+a+b+c = d)
    (zero : 3*d ≤ 5*r) (largest : b ≤ a ∧ c ≤ a)
    (close : 5*e < 2*d) (pair : 2*d ≤ 3*(b+c+e)) : False := by
  omega

/-- The bools denote existence of a completion at each of four prefixes.
If nonzero cases tie, take the earliest largest nonzero atom. -/
def deleteIndex (d r a b c : Nat) : Fin 4 :=
  if 5*r < 3*d then 0 else if b ≤ a ∧ c ≤ a then 1 else if c ≤ b then 2 else 3

def sole (yes : Fin 4 → Prop) (i : Fin 4) :=
  yes i ∧ ∀ j, yes j → j = i

theorem keep (yes : Fin 4 → Prop) (d r a b c e : Nat)
    (total : r+a+b+c = d) (close : 5*e < 2*d)
    (h0 : sole yes 0 → d ≤ r+e)
    (h1 : sole yes 1 → 2*d ≤ 3*(b+c+e))
    (h2 : sole yes 2 → 2*d ≤ 3*(a+c+e))
    (h3 : sole yes 3 → 2*d ≤ 3*(a+b+e))
    (someYes : ∃ j, yes j) :
    ∃ j, yes j ∧ j ≠ deleteIndex d r a b c := by
  have bad : ¬sole yes (deleteIndex d r a b c) := by
    unfold deleteIndex
    split
    · intro h
      have := h0 h
      omega
    split
    · exact fun h => excludedPair d a b c r e total (by omega) (by omega) close (h1 h)
    split
    · exact fun h => excludedPair d b a c r e (by omega) (by omega) (by omega) close (h2 h)
    · exact fun h => excludedPair d c a b r e (by omega) (by omega) (by omega) close (h3 h)
  apply Classical.byContradiction
  intro gone
  have only : ∀ j, yes j → j = deleteIndex d r a b c := by
    intro j hj
    apply Classical.byContradiction
    intro h
    exact gone ⟨j, hj, h⟩
  obtain ⟨j,hj⟩ := someYes
  exact bad ⟨(only j hj) ▸ hj, only⟩

/-- Equality in the one-point and three-point comparisons leaves just
the non-dyadic minimax law if the same coin must handle every file. -/
theorem uniqueCoin (d r a b c : Nat) (total : r+a+b+c = d) (point : 3*d ≤ 5*r)
    (A : 4*d ≤ 15*(b+c)) (B : 4*d ≤ 15*(a+c)) (C : 4*d ≤ 15*(a+b)) :
    5*r = 3*d ∧ 15*a = 2*d ∧ 15*b = 2*d ∧ 15*c = 2*d := by
  omega

/-- One good pair among 2^(2N) adds four tickets on the scale d=2^(2N+6). -/
theorem correction (d : Nat) (pos : d > 0) :
    let b := 2*d/15
    15*b ≤ 2*d ∧ 2*d < 15*(b+4) ∧ 3*b+d/16 ≤ d ∧ d < 2*(d-3*b-d/16) := by
  dsimp
  omega

/-- With s valid atoms the sum of min(d,s*p) must be ≥ 3*s*d/5.
The lower bound on r applies when at least two atoms are valid. -/
theorem overlap (d r a b c : Nat) (known : d ≤ 2*r)
    (A : 2*d ≤ 15*a) (B : 2*d ≤ 15*b) (C : 2*d ≤ 15*c) :
    6*d ≤ 5*(min d (2*r) + min d (2*a)) ∧
    9*d ≤ 5*(min d (3*r) + min d (3*a) + min d (3*b)) ∧
    12*d ≤ 5*(min d (4*r) + min d (4*a) + min d (4*b) + min d (4*c)) := by
  omega

#print axioms costs
#print axioms oneControl
#print axioms excludedPair
#print axioms keep
#print axioms uniqueCoin
#print axioms correction
#print axioms overlap

end TwoFifthsSyndromeSupport
