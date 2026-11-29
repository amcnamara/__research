import Std.Tactic

namespace PartialSignedCurrentReports

/-- The spin insertion at an occupied row is b/a, and at an empty one is
a/b. With common denominator a*b these numerators are b*b and a*a. -/
def insertion (a b : Int) (occupied : Bool) : Int :=
  if occupied then b*b else a*a

def selector (a b : Int) (wanted occupied : Bool) : Int :=
  if wanted then insertion a b occupied - a*a else b*b - insertion a b occupied

theorem occupancyIndicator (a b : Int) (wanted occupied : Bool) :
    selector a b wanted occupied =
      if wanted == occupied then b*b-a*a else 0 := by
  cases wanted <;> cases occupied <;> simp [selector,insertion]

/-- Addresses may be different on each branch. Leaves record nonnegative
charges for the absolute signed mass of the observed history. -/
inductive ProbeTree : Nat → Type where
  | leaf (charge : Nat) : ProbeTree 0
  | ask {n : Nat} (address : Nat) (zero one : ProbeTree n) : ProbeTree (n+1)

def total : ProbeTree n → Nat
  | .leaf charge => charge
  | .ask _ zero one => total zero + total one

def Fits (a b : Nat) : {n : Nat} → ProbeTree n → Nat → Prop
  | _, .leaf charge, budget => charge ≤ budget
  | _, .ask _ zero one, budget => Fits a b zero (b*budget) ∧ Fits a b one (a*budget)

/-- Summing bounds weighted by the read bits charges (a+b)^n even
when the choice of the next row depends on the whole previous history. -/
theorem adaptiveBudget (a b : Nat) {n : Nat} (tree : ProbeTree n) (budget : Nat)
    (ok : Fits a b tree budget) : total tree ≤ (a+b)^n*budget := by
  induction tree generalizing budget with
  | leaf charge => simpa [total,Fits] using ok
  | @ask n address zero one iz io =>
    have hz := iz (b*budget) ok.1
    have ho := io (a*budget) ok.2
    have bound := Nat.add_le_add hz ho
    simp only [total]
    refine Nat.le_trans bound ?_
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.add_mul,Nat.mul_add]
    omega

#print axioms occupancyIndicator
#print axioms adaptiveBudget

end PartialSignedCurrentReports
