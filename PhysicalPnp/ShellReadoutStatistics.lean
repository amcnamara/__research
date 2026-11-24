import PhysicalPnp.ShellReadoutWires
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A uniform record ensemble turns the finite signal-speed bound into an
exact readout-accuracy statement. Pairing by a single remote-bit flip works
for every controller, and independently for every common random seed. -/

namespace PhysicalPnp.ShellReadout

open scoped BigOperators

def toggleFar (x : Record n) : Record n :=
  Function.update x (far n) (!(x (far n)))

private theorem toggle_twice (x : Record n) : toggleFar (toggleFar x) = x := by
  funext v
  by_cases atFar : v=far n
  · subst v; simp [toggleFar]
  · simp [toggleFar,Function.update_of_ne atFar]

private def flipEquiv (n : ℕ) : Equiv.Perm (Record n) :=
  ⟨toggleFar,toggleFar,toggle_twice,toggle_twice⟩

theorem early_flip (P : Controller n Q) (x : Record n) (t : ℕ) (early : t < n+1) :
    P.read (toggleFar x) t = P.read x t := by
  apply congrArg P.observe
  apply before_site P _ _ (origin n) (far n)
  · intro v off
    exact Function.update_of_ne off _ _
  · simpa using early

theorem toggled_decoding (x : Record n) :
    (encoding n).symm (toggleFar x) (origin n) = !((encoding n).symm x (origin n)) := by
  rw [decode_origin,decode_origin]
  simp only [toggleFar,Function.update_self,Function.update_of_ne (Ne.symm (far_ne_origin _))]
  cases x (origin n) <;> cases x (far n) <;> rfl

def correctRecords (P : Controller n Q) (t : ℕ) : Finset (Record n) :=
  Finset.univ.filter (fun x => P.read x t = (encoding n).symm x (origin n))

/-- On the full finite uniform record ensemble an observer before the light
cone arrives has accuracy exactly one half, for any amount of local memory. -/
theorem half_early (P : Controller n Q) (t : ℕ) (early : t < n+1) :
    2*(correctRecords P t).card = 2^(6*(n+1)^2+2) := by
  let s (x : Record n) : ℕ := if P.read x t = (encoding n).symm x (origin n) then 1 else 0
  have count : (∑ x : Record n, s x) = (correctRecords P t).card := by
    simp [s,correctRecords]
  have each (x : Record n) : s x + s (flipEquiv n x) = 1 := by
    change (if _ then 1 else 0)+(if P.read (toggleFar x) t=(encoding n).symm (toggleFar x) (origin n)
      then 1 else 0)=1
    rw [early_flip P x t early,toggled_decoding]
    cases P.read x t <;> cases (encoding n).symm x (origin n) <;> rfl
  calc
    2*(correctRecords P t).card = (∑ x : Record n, s x) + ∑ x : Record n, s x := by rw [count,two_mul]
    _ = (∑ x : Record n, s x) + ∑ x : Record n, s (flipEquiv n x) :=
      congrArg ((∑ x : Record n, s x)+·) (Equiv.sum_comp (flipEquiv n) s).symm
    _ = ∑ _x : Record n, 1 := by rw [← Finset.sum_add_distrib]; simp only [each]
    _ = _ := by simpa only [Finset.sum_const,Finset.card_univ,nsmul_one,Nat.cast_id] using record_count n

/-- Common random seed, independent of the deposited record. The numerator
counts correct seed/record pairs exactly, including both conditioning steps. -/
theorem uniform_seeds {S : Type*} [Fintype S] (P : S → Controller n Q) (t : ℕ) (early : t < n+1) :
    2*(∑ s : S, (correctRecords (P s) t).card) = Fintype.card S * 2^(6*(n+1)^2+2) := by
  simp [Finset.mul_sum,half_early _ _ early]

end PhysicalPnp.ShellReadout
