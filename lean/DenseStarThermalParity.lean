import Std.Tactic

namespace DenseStarThermalParity

def signed (positive : Bool) (t : Int) : Int := if positive then t else -t

/-- A sign swap at one port adds two to the received four-residue sum for
every all-odd site assignment, before or after another swap at this site. -/
theorem oddPortToggle (rest t : Int) (odd : t % 2 = 1) (s : Bool) :
    (rest + signed (!s) t) % 4 = (rest + signed s t + 2) % 4 := by
  cases s <;> simp [signed] <;> omega

/-- Unnormalized signed sum over subsets. A true entry means that the
row target disagrees with the Fourier character. The integer weights a,b
are the unselected and selected amplitudes. -/
def thermalSum (a b : Int) : List Bool → Int
  | [] => 1
  | missed :: rows =>
      a * thermalSum a b rows + (if missed then -b else b) * thermalSum a b rows

def misses : List Bool → Nat
  | [] => 0
  | m :: rows => (if m then 1 else 0) + misses rows

theorem signedTransform (a b : Int) (rows : List Bool) :
    thermalSum a b rows = (a+b)^(misses (rows.map Bool.not)) * (a-b)^(misses rows) := by
  induction rows with
  | nil => simp [thermalSum,misses]
  | cons m ms ih =>
    simp only [thermalSum,← Int.add_mul,ih]
    cases m <;> simp [misses,Nat.one_add,Int.pow_succ,Int.sub_eq_add_neg] <;> ac_rfl

def weight (s t : Nat) (m : Bool) : Nat := if m then s else t
def numerator (s t : Nat) (m : Bool) : Nat := if m then t*t else s*s

/-- Multiplying by the same denominator checks the exact reweighting
ratio when a physical sign-quota exchange changes two mismatch bits. -/
theorem exchangeRatio (s t rest : Nat) (a b : Bool) :
    (s*s)*(t*t)*(rest * weight s t (!a) * weight s t (!b)) =
    (rest * weight s t a * weight s t b) * numerator s t a * numerator s t b := by
  cases a <;> cases b <;> simp [weight,numerator] <;> ac_rfl

#print axioms oddPortToggle
#print axioms signedTransform
#print axioms exchangeRatio

end DenseStarThermalParity
