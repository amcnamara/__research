import IndependentBlockSum

/-! A block-diagonal determinant covers six out of sixteen normalized sign patterns per block.
The same concrete integer tables certify the nonzero permanent on the odd-prime slice. -/
namespace SignedDeterminantBlockCover

open IndependentBlockSum

abbrev Pattern := Fin 16

def patterns : List Pattern := List.finRange 16

def signAt (x i : Nat) : Int := if x.testBit i then -1 else 1

def smallDet (x : Nat) : Int :=
  (signAt x 0 - 1) * (signAt x 3 - 1) - (signAt x 1 - 1) * (signAt x 2 - 1)

def smallPer (x : Nat) : Int :=
  let a := signAt x 0
  let b := signAt x 1
  let c := signAt x 2
  let d := signAt x 3
  a*d + b*c + a + b + c + d

def live (s x : Pattern) : Nat := if smallDet (s.val ^^^ x.val) == 0 then 0 else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem localCounts : ∀ s : Pattern, ((patterns.map (live s)).sum = 6) := by decide

theorem localValues : ∀ x : Pattern,
    (smallPer x.val).natAbs ∈ [2, 6] ∧ (smallDet x.val).natAbs ∈ [0, 4] := by decide

def words : Nat → List (List Pattern)
  | 0 => [[]]
  | n + 1 => patterns.flatMap (fun x => (words n).map (x :: ·))

private theorem commonDomain (ss : List Pattern) :
    tuples (fun _ : Pattern => patterns) ss = words ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [tuples, List.length_cons, words, ih]

private theorem blockProduct (ss : List Pattern) :
    IndependentBlockSum.product (ss.map (fun s => (patterns.map (live s)).sum)) = 6^ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons, IndependentBlockSum.product, ih, localCounts, List.length_cons,
      Nat.pow_succ, Nat.mul_comm]

theorem oneSigning (ss : List Pattern) :
    ((words ss.length).map (weight live ss)).sum = 6^ss.length := by
  rw [← commonDomain, sumProduct, blockProduct]

private theorem sliceLength {α β : Type} (choices : List α) (tails : List (List β))
    (attach : α → List β → List β) :
    (choices.flatMap (fun a => tails.map (attach a))).length = choices.length * tails.length := by
  induction choices with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private theorem domainLength (n : Nat) : (words n).length = 16^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, sliceLength, ih, Nat.pow_succ]
    exact Nat.mul_comm _ _

def multiplicity (ss : List (List Pattern)) (x : List Pattern) : Nat :=
  (ss.map (fun s => weight live s x)).sum

private theorem addTotals {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem totalMass (n : Nat) (ss : List (List Pattern))
    (lengths : ∀ s ∈ ss, s.length = n) :
    ((words n).map (multiplicity ss)).sum = ss.length * 6^n := by
  induction ss with
  | nil =>
    suffices ∀ xs : List (List Pattern), (xs.map (multiplicity [])).sum = 0 by
      simpa using this (words n)
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa only [List.map_cons, List.sum_cons, multiplicity, List.map_nil,
        List.sum_nil, Nat.zero_add] using ih
  | cons s ss ih =>
    have line := oneSigning s
    have len := lengths s (List.mem_cons_self ..)
    rw [len] at line
    change ((words n).map (fun x => weight live s x + multiplicity ss x)).sum = _
    rw [addTotals, line, ih (fun s' h => lengths s' (List.mem_cons_of_mem _ h)),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem countCovered {α : Type} (xs : List α) (f : α → Nat)
    (covered : ∀ x ∈ xs, 0 < f x) : xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h := covered x (List.mem_cons_self ..)
    have rest := ih (fun y hy => covered y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- An exact linear identity for a permanent that stays nonzero on all sign blocks must cover the
whole slice. Its support budget is independent of the values of the linear coefficients. -/
theorem coveringBudget (n : Nat) (signings : List (List Pattern))
    (lengths : ∀ s ∈ signings, s.length = n)
    (covered : ∀ x ∈ words n, 0 < multiplicity signings x) :
    16^n ≤ signings.length * 6^n := by
  have result := countCovered (words n) (multiplicity signings) covered
  rw [domainLength, totalMass n signings lengths] at result
  exact result

end SignedDeterminantBlockCover
