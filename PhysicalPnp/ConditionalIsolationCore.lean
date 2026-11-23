import PhysicalPnp.IsolationAdvice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-! Integer conditional expectations for a table of equal-width binary seeds. -/

namespace PhysicalPnp.ConditionalIsolation

abbrev Bits (h : ℕ) := Fin h → Bool

def mass {h : ℕ} (loss : Bits h → ℕ) : ℕ := ∑ z, loss z

theorem mass_split {h : ℕ} (loss : Bits (h+1) → ℕ) :
    mass loss = mass (fun z => loss (Fin.cons false z)) + mass (fun z => loss (Fin.cons true z)) := by
  unfold mass
  rw [← (Fin.consEquiv (fun _ : Fin (h + 1) => Bool)).sum_comp loss,
    Fintype.sum_prod_type, Fintype.sum_bool]
  exact add_comm _ _

/-- The denominator is common to the two children. A tie goes to false. -/
def firstBit {h : ℕ} (loss : Bits (h+1) → ℕ) : Bool :=
  decide (mass (fun z => loss (Fin.cons true z)) < mass (fun z => loss (Fin.cons false z)))

def choose : (h : ℕ) → (Bits h → ℕ) → Bits h
  | 0, _ => Fin.elim0
  | h+1, loss =>
    let b := firstBit loss
    Fin.cons b (choose h (fun z => loss (Fin.cons b z)))

theorem choose_bound (h : ℕ) (loss : Bits h → ℕ) : 2 ^ h * loss (choose h loss) ≤ mass loss := by
  induction h with
  | zero =>
    simp only [choose, mass, pow_zero, one_mul, Fintype.sum_unique]
    exact le_of_eq (congrArg loss (Subsingleton.elim _ _))
  | succ h ih =>
    rw [mass_split, pow_succ]
    by_cases low : mass (fun z => loss (Fin.cons true z)) < mass (fun z => loss (Fin.cons false z))
    · simp only [choose, firstBit, low, decide_true]
      have bound := ih (fun z => loss (Fin.cons true z))
      nlinarith only [bound, low]
    · simp only [choose, firstBit, low, decide_false]
      have bound := ih (fun z => loss (Fin.cons false z))
      nlinarith only [bound, low]

variable {X : Type} {h : ℕ}

def misses (good : X → Bits h → Bool) (x : X) : ℕ :=
  (Finset.univ.filter (fun z => good x z = false)).card

def remain (good : X → Bits h → Bool) (xs : Finset X) (z : Bits h) : Finset X :=
  xs.filter (fun x => good x z = false)

/-- Sum, over still-uncovered inputs, of the number of missing assignments to every future row. -/
def potential (good : X → Bits h → Bool) (t : ℕ) (xs : Finset X) : ℕ :=
  ∑ x ∈ xs, (misses good x) ^ t

def rowLoss (good : X → Bits h → Bool) (t : ℕ) (xs : Finset X) (z : Bits h) : ℕ :=
  potential good t (remain good xs z)

/-- At any prefix, count the failing completions of this row separately for each input.
The suffix map may attach any fixed prefix, including either value of the bit being compared. -/
theorem prefix_mass {u : ℕ} (good : X → Bits h → Bool) (t : ℕ) (xs : Finset X)
    (complete : Bits u → Bits h) :
    mass (fun tail => rowLoss good t xs (complete tail)) =
      ∑ x ∈ xs, (Finset.univ.filter (fun tail => good x (complete tail) = false)).card *
        (misses good x)^t := by
  simp only [mass, rowLoss, potential, remain, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The integer may be hard to compute even when its binary representation is short. -/
theorem prefix_bits {u n : ℕ} (good : Bits n → Bits h → Bool) (t : ℕ) (xs : Finset (Bits n))
    (complete : Bits u → Bits h) :
    mass (fun tail => rowLoss good t xs (complete tail)) < 2 ^ (n + u + h*t + 1) := by
  have cardBound {q : ℕ} (s : Finset (Bits q)) : s.card ≤ 2 ^ q := by simpa [Bits] using s.card_le_univ
  rw [prefix_mass]
  calc
    _ ≤ ∑ _ ∈ xs, 2 ^ u * (2 ^ h)^t := by
      apply Finset.sum_le_sum
      intro x _
      exact Nat.mul_le_mul (cardBound _) (Nat.pow_le_pow_left (cardBound _) t)
    _ = xs.card * (2 ^ u * (2 ^ h)^t) := by simp
    _ ≤ 2 ^ n * (2 ^ u * (2 ^ h)^t) := Nat.mul_le_mul_right _ (cardBound xs)
    _ = 2 ^ (n + u + h*t) := by rw [pow_add, pow_add, pow_mul, Nat.mul_assoc]
    _ < 2 ^ (n + u + h*t + 1) := by rw [pow_succ]; have := Nat.two_pow_pos (n+u+h*t); omega

theorem row_mass (good : X → Bits h → Bool) (t : ℕ) (xs : Finset X) :
    mass (rowLoss good t xs) = potential good (t+1) xs := by
  simp only [mass, rowLoss, potential, remain, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pow_succ, Nat.mul_comm]
  rfl

/-- Each row is chosen one bit at a time. Later rows still range independently over all seeds. -/
def rows (good : X → Bits h → Bool) : ℕ → Finset X → List (Bits h)
  | 0, _ => []
  | t+1, xs =>
    let z := choose h (rowLoss good t xs)
    z :: rows good t (remain good xs z)

@[simp] theorem rows_length (good : X → Bits h → Bool) (t : ℕ) (xs : Finset X) :
    (rows good t xs).length = t := by
  induction t generalizing xs <;> simp_all [rows]

def uncovered (good : X → Bits h → Bool) : List (Bits h) → Finset X → Finset X
  | [], xs => xs
  | z :: zs, xs => uncovered good zs (remain good xs z)

theorem mem_uncovered (good : X → Bits h → Bool) (zs : List (Bits h)) (xs : Finset X) (x : X) :
    x ∈ uncovered good zs xs ↔ x ∈ xs ∧ ∀ z ∈ zs, good x z = false := by
  induction zs generalizing xs with
  | nil => simp [uncovered]
  | cons z zs ih => simp [uncovered, ih, remain, and_assoc]

theorem residual_bound (good : X → Bits h → Bool) (t : ℕ) (xs : Finset X) :
    (2 ^ h)^t * (uncovered good (rows good t xs) xs).card ≤ potential good t xs := by
  induction t generalizing xs with
  | zero => simp [potential, rows, uncovered]
  | succ t ih =>
    let z := choose h (rowLoss good t xs)
    let rest := remain good xs z
    have pick : 2 ^ h * potential good t rest ≤ potential good (t+1) xs := by
      simpa only [row_mass] using choose_bound h (rowLoss good t xs)
    rw [rows, uncovered, pow_succ]
    change (2 ^ h) ^ t * 2 ^ h * (uncovered good (rows good t rest) rest).card ≤ _
    calc
      _ = 2 ^ h * ((2 ^ h)^t * (uncovered good (rows good t rest) rest).card) := by ring
      _ ≤ 2 ^ h * potential good t rest := Nat.mul_le_mul_left _ (ih rest)
      _ ≤ _ := pick

private theorem split_count (good : X → Bits h → Bool) (x : X) :
    misses good x + (Finset.univ.filter (fun z => good x z = true)).card = 2 ^ h := by
  simpa [misses, Bits] using Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (Bits h))) (fun z => good x z = false)

theorem potential_small (good : X → Bits h → Bool) (xs : Finset X) {B r : ℕ} (positive : 0 < B)
    (density : ∀ x ∈ xs, 2 ^ h ≤ B * (Finset.univ.filter (fun z => good x z = true)).card)
    (small : xs.card < 2 ^ r) : potential good (B*r) xs < (2^h)^(B*r) := by
  have each (x) (hx : x ∈ xs) : 2^r * (misses good x)^(B*r) ≤ (2^h)^(B*r) := by
    have parts := split_count good x
    have half := IsolationAdvice.halve positive (parts.trans_le (density x hx))
    rw [parts] at half
    simpa [mul_pow, pow_mul] using Nat.pow_le_pow_left half r
  have total : 2^r * potential good (B*r) xs ≤ xs.card * (2^h)^(B*r) := by
    rw [potential, Finset.mul_sum]
    simpa using Finset.sum_le_sum each
  by_contra! large
  have cap : 0 < (2^h)^(B*r) := by positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right small cap)) ((Nat.mul_le_mul_left (2^r) large).trans total)

theorem rows_cover (good : X → Bits h → Bool) (xs : Finset X) {B r : ℕ} (positive : 0 < B)
    (density : ∀ x ∈ xs, 2 ^ h ≤ B * (Finset.univ.filter (fun z => good x z = true)).card)
    (small : xs.card < 2 ^ r) (x : X) (hx : x ∈ xs) :
    ∃ z ∈ rows good (B*r) xs, good x z = true := by
  by_contra! none
  have member := (mem_uncovered good (rows good (B*r) xs) xs x).mpr
    ⟨hx, fun z hz => Bool.eq_false_iff.mpr (none z hz)⟩
  have one := Finset.card_pos.mpr ⟨x, member⟩
  have stop := (residual_bound good (B*r) xs).trans_lt (potential_small good xs positive density small)
  exact (not_lt_of_ge (Nat.mul_le_mul_left ((2^h)^(B*r)) (show 1 ≤ _ from one))) (by simpa using stop)

/-- A structured case with a count-free table. Each success region in the seed bits
is one affine parity equation, and its right-hand side may depend on the input. -/
def paritySeed {h : ℕ} (active : Finset (Fin h)) (z : Bits h) : Bool :=
  decide ((active.filter (fun i => z i)).card % 2 = 1)

def unitSeed {h : ℕ} (i : Fin h) : Bits h := fun j => decide (j = i)

def affineTable (h : ℕ) : List (Bits h) := (fun _ => false) :: List.ofFn unitSeed

@[simp] theorem affineTable_length (h : ℕ) : (affineTable h).length = h+1 := by simp [affineTable]

theorem affineTable_hits {h : ℕ} (active : Finset (Fin h)) (target : Bool)
    (possible : ∃ z, paritySeed active z = target) :
    ∃ z ∈ affineTable h, paritySeed active z = target := by
  cases target with
  | false => exact ⟨fun _ => false, by simp [affineTable], by simp [paritySeed]⟩
  | true =>
    have pos : active.Nonempty := by
      by_contra empty
      obtain ⟨z,hz⟩ := possible
      simp [paritySeed,Finset.not_nonempty_iff_eq_empty.mp empty] at hz
    obtain ⟨i,hi⟩ := pos
    have one : active.filter (fun j => unitSeed i j) = {i} := by
      ext j
      simp [unitSeed]
      exact fun e => e ▸ hi
    exact ⟨unitSeed i, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩), by simp [paritySeed,one]⟩

end PhysicalPnp.ConditionalIsolation
