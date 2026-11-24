import PhysicalPnp.HistoryWriterPadding
import Mathlib.Data.Nat.Pairing

/-! A single polynomial-clock native writer per verifier code prepares
addresses for a shared oracle. The raw input is an unchanged prefix.
The total length encodes the verifier and the input length, and strictly
exceeds every query word within the verifier's length budget. -/
namespace PhysicalPnp.PaddedOracle

abbrev Budgets := ℕ → Polynomial ℕ

def inner (q : Budgets) (i n : ℕ) := (q i).eval n + n + i + 1

def size (q : Budgets) (i n : ℕ) := Nat.pair i (Nat.pair n (inner q i n))

theorem size_eq (q : Budgets) (i n : ℕ) :
    size q i n = ((inner q i n)^2+n)^2+i := by
  have hn : n < inner q i n := by unfold inner; omega
  have hi : i < inner q i n := by unfold inner; omega
  have sq : inner q i n ≤ inner q i n*inner q i n := Nat.le_mul_of_pos_right _ (by omega)
  simp [size, Nat.pair, hn, show i<inner q i n*inner q i n+n by omega, pow_two]

theorem fits (q : Budgets) (i n : ℕ) : n ≤ size q i n ∧ (q i).eval n < size q i n := by
  have hn : n < inner q i n := by unfold inner; omega
  have hq : (q i).eval n < inner q i n := by unfold inner; omega
  have step (s : ℕ) (positive : 0 < s) : s ≤ s^2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_right s positive
  have a := step (inner q i n) (by omega)
  have b := step ((inner q i n)^2+n) (by omega)
  rw [size_eq]
  omega

noncomputable def addressPolynomial (q : Budgets) (i : ℕ) : Polynomial ℕ :=
  ((q i + Polynomial.X + Polynomial.C i + 1)^2 + Polynomial.X)^2 + Polynomial.C i

theorem eval_address (q : Budgets) (i n : ℕ) : (addressPolynomial q i).eval n = size q i n := by
  simp [addressPolynomial, size_eq, inner]

def address (q : Budgets) (i : ℕ) (x : Word) : Word :=
  x ++ List.replicate (size q i x.length - x.length) false

/-- Evaluate a request once the numerical query budget has been computed. -/
def requestAt (bound i : ℕ) (x : Word) : Word :=
  let n := x.length
  x ++ List.replicate (Nat.pair i (Nat.pair n (bound+n+i+1)) - n) false

theorem requestAt_eq (q : Budgets) (i : ℕ) (x : Word) :
    requestAt ((q i).eval x.length) i x = address q i x := rfl

theorem length_address (q : Budgets) (i : ℕ) (x : Word) : (address q i x).length = size q i x.length := by
  simp [address, Nat.add_sub_of_le (fits q i x.length).1]

def decode (w : Word) : ℕ × Word :=
  let outer := Nat.unpair w.length
  (outer.1, w.take (Nat.unpair outer.2).1)

theorem decode_address (q : Budgets) (i : ℕ) (x : Word) : decode (address q i x) = (i,x) := by
  simp only [decode, length_address, size, Nat.unpair_pair]
  simp [address]

theorem injective (q : Budgets) {i j : ℕ} {x y : Word} (eq : address q i x = address q j y) :
    i = j ∧ x = y := by
  simpa only [decode_address, Prod.mk.injEq] using congrArg decode eq

theorem shorter (q : Budgets) (i : ℕ) (x w : Word) (limit : w.length ≤ (q i).eval x.length) :
    w.length < (address q i x).length := by rw [length_address]; exact limit.trans_lt (fits ..).2

/-- For each fixed code the same actual tape writer works at every length.
The writer's decoded tape and returned origin meet the native reduction API. -/
theorem native_address (q : Budgets) (i : ℕ) : MachineReduction.Writes (address q i) := by
  simpa only [eval_address, address] using HistoryWriter.Padding.padded (addressPolynomial q i) false
    (fun n => (eval_address q i n).symm ▸ (fits q i n).1)

end PhysicalPnp.PaddedOracle
