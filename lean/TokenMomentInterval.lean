import ConditionedAffineCharacterGram

namespace TokenMomentInterval

/- Work with a common positive denominator. A list stores the diagonal
token masses and the corresponding moments against a signed site bit.
Each unordered cross moment of two distinct tokens appears once. -/

structure Column where
  site : Int
  links : List (Int × Int)
  cross : List Int
  loss : Int

def Column.taken (c : Column) : Int := (c.links.map Prod.fst).sum

def Column.energy (c : Column) : Int :=
  c.site + (c.links.map fun p => p.1 - 2*p.2).sum + 2*c.cross.sum

def Column.certified (c : Column) : Prop :=
  (∀ p ∈ c.links, p.1 = p.2) ∧ (∀ a ∈ c.cross, a = 0) ∧ -c.loss ≤ c.energy

theorem expand (c : Column) (ok : c.certified) : c.energy = c.site - c.taken := by
  have links (ps : List (Int × Int)) (h : ∀ p ∈ ps, p.1 = p.2) :
      (ps.map fun p => p.1 - 2*p.2).sum = -(ps.map Prod.fst).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have e := h p (by simp)
      have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp only [List.map_cons, List.sum_cons]
      omega
  have zero (xs : List Int) (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.sum_cons, h x (by simp), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
      decide
  unfold Column.energy Column.taken
  rw [links c.links ok.1, zero c.cross ok.2.1]
  omega

theorem capacity (cols : List Column) (ok : ∀ c ∈ cols, c.certified) :
    (cols.map Column.taken).sum ≤ (cols.map Column.site).sum + (cols.map Column.loss).sum := by
  induction cols with
  | nil => simp
  | cons c cols ih =>
    have h := ok c (by simp)
    have m := h.2.2
    rw [expand c h] at m
    have rest := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- This is used only when the tested total is an integer.
The individual marginals in a relaxation can be fractional. -/
theorem rounded (cols : List Column) (k w d : Int) (pos : 0 < d)
    (ok : ∀ c ∈ cols, c.certified)
    (mass : (cols.map Column.taken).sum = k*d)
    (amount : (cols.map Column.site).sum = w*d)
    (small : (cols.map Column.loss).sum < d) : k ≤ w := by
  have cap := capacity cols ok
  have no : ¬ w+1 ≤ k := by
    intro lt
    have step := Int.mul_le_mul_of_nonneg_right lt (Int.le_of_lt pos)
    rw [Int.add_mul, Int.one_mul] at step
    omega
  omega

def Test (cols : List Column) (k w d : Int) : Prop :=
  (∀ c ∈ cols, c.certified) ∧
  (cols.map Column.taken).sum = k*d ∧ (cols.map Column.site).sum = w*d ∧
  (cols.map Column.loss).sum < d

/-- Both tests refer to w, including after shifting it by a multiple
of fifteen. No conclusion follows for unrelated totals at the two primes. -/
theorem common (lower upper : List Column) (k b sign w d r s t : Int)
    (mult : k = 15*r) (pos : 0 < d)
    (bits : 0 ≤ sign ∧ sign ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1)
    (lo : Test lower k w d) (hi : Test upper k (2*k+13-w) d)
    (three : b+w+sign = 3*s) (five : b+w+sign = 5*t) : b = sign := by
  have a := rounded lower k w d pos lo.1 lo.2.1 lo.2.2.1 lo.2.2.2
  have c := rounded upper k (2*k+13-w) d pos hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  exact ConditionedAffineCharacterGram.opposite sign b (w-k) (s-5*r) (t-3*r)
    bits (by omega) (by omega) (by omega)

#print axioms expand
#print axioms capacity
#print axioms rounded
#print axioms common
end TokenMomentInterval
