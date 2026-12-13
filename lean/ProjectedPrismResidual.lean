import Std

/-! Finite first-return masses after projecting out the witnesses.
Each list slot is one distinct address. All masses use integer counts
on one denominator and the omitted outcomes include invalid witnesses. -/
namespace ProjectedPrismResidual

/-- Number of tapes reporting a given address, per one-step successful tape.
Suffixes following that success are unrestricted. -/
def paths (D F : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => D ^ t + F * paths D F t

private theorem scaleSum (xs : List Nat) (u : Nat) :
    (xs.map (fun a => a * u)).sum = xs.sum * u := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [Nat.add_mul, ih]

/-- Counts for a finite batch. Apply once at fixed tape and size guess
to the isolating blocks, then to the averaged outer trials. -/
theorem firstReturn (xs : List Nat) (D F : Nat) (step : xs.sum + F = D) (t : Nat) :
    (xs.map (fun a => a * paths D F t)).sum + F ^ t = D ^ t := by
  rw [scaleSum]
  induction t with
  | zero => simp [paths]
  | succ t ih =>
    calc
      xs.sum * paths D F (t+1) + F^(t+1)
          = xs.sum * D^t + F * (xs.sum * paths D F t + F^t) := by
              rw [paths, Nat.mul_add, Nat.add_assoc, Nat.mul_add F, Nat.pow_succ]
              ac_rfl
      _ = D^(t+1) := by
              rw [ih, ← Nat.add_mul, step, Nat.pow_succ, Nat.mul_comm]

/-- If all per-address correction weights are feasible, their sum is
exactly the unused count multiplied by the number of addresses. -/
private theorem addBack (s Z : Nat) (xs : List Nat)
    (cap : ∀ a ∈ xs, s * a ≤ Z) :
    (xs.map (fun a => Z - s * a)).sum + s * xs.sum = xs.length * Z := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := Nat.sub_add_cancel (cap a (by simp))
    have tail := ih (fun b hb => cap b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    omega

theorem residual (Z R : Nat) (xs : List Nat) (total : xs.sum + R = Z)
    (cap : ∀ a ∈ xs, xs.length * a ≤ Z) :
    (xs.map (fun a => Z - xs.length * a)).sum = xs.length * R ∧
      ∀ a ∈ xs, xs.length * a + (Z - xs.length * a) = Z := by
  constructor
  · have h := addBack xs.length Z xs cap
    have e : xs.length * xs.sum + xs.length * R = xs.length * Z := by
      rw [← Nat.mul_add, total]
    omega
  · exact fun a ha => Nat.add_sub_of_le (cap a ha)

#print axioms firstReturn
#print axioms residual

end ProjectedPrismResidual
