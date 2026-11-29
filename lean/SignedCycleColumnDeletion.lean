import Std

/-! The pairing convention for signed two-entry rows in a forbidden square minor. -/
namespace SignedCycleColumnDeletion

def sign (negative : Bool) : Int := if negative then -1 else 1

def charge : List (Bool × Bool) → Int
  | [] => 0
  | (a,b) :: rows => sign a + sign b + charge rows

/-- Negate one column sign at each end when needed to make the two row coefficients opposite. -/
def step (pair : Bool × Bool) (phase : Bool) : Bool :=
  if pair.1 = pair.2 then !phase else phase

def walk : List (Bool × Bool) → Bool → Bool
  | [], phase => phase
  | pair :: rows, phase => walk rows (step pair phase)

def encoded (phase : Bool) : Int := if phase then 2 else 0

theorem transport_charge (rows : List (Bool × Bool)) (phase : Bool) :
    (encoded (walk rows phase) - encoded phase - charge rows) % 4 = 0 := by
  induction rows generalizing phase with
  | nil => simp [walk, charge]
  | cons pair rows ih =>
    have rest := ih (step pair phase)
    obtain ⟨a,b⟩ := pair
    cases a <;> cases b <;> cases phase <;>
      simp [walk, charge, step, sign, encoded] at rest ⊢ <;> omega

/-- Every opening phase closes exactly when the signed sum of the cycle entries is 0 mod 4. -/
theorem closes_iff_camion (rows : List (Bool × Bool)) (phase : Bool) :
    walk rows phase = phase ↔ charge rows % 4 = 0 := by
  have relation := transport_charge rows phase
  cases phase <;> generalize h : walk rows _ = endpoint at relation ⊢ <;>
    cases endpoint <;> simp [encoded] at relation ⊢ <;> omega

end SignedCycleColumnDeletion
