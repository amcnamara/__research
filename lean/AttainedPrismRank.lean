import Std

namespace AttainedPrismRank

private theorem lower (ns : List Nat) (positive : ∀ n ∈ ns, 0 < n) :
    ns.length ≤ ns.sum := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    have pa : 0 < a := positive a (by simp)
    have rest := ih fun n h => positive n (List.mem_cons_of_mem a h)
    simp only [List.sum_cons, List.length_cons]
    omega

/-- The budget of one shore forces every odd out-degree of a triangle to equal one. -/
theorem all_single (ns : List Nat) (positive : ∀ n ∈ ns, 0 < n)
    (total : ns.sum ≤ ns.length) : ∀ n ∈ ns, n = 1 := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    have pa : 0 < a := positive a (by simp)
    have ps : ∀ n ∈ ns, 0 < n := by
      intro n hn
      exact positive n (List.mem_cons_of_mem a hn)
    have bound := lower ns ps
    simp only [List.sum_cons, List.length_cons] at total
    intro n mem
    cases List.mem_cons.mp mem with
    | inl ha => omega
    | inr hn => exact ih ps (by omega) n hn

/-- Each chosen external leg agrees with the opposite internal edge. -/
theorem triangle (u v w a b c : Nat)
    (hu : u + b + c = 1) (hv : v + a + c = 1) (hw : w + a + b = 1) :
    0 < u + v + w ∧ (u + v + w = 1 → u = a ∧ v = b ∧ w = c) := by
  omega

/-- On a path of t triangles the t−1 measured edge differences have full row
rank on the independent internal triangle cycles. Explicit right inverse. -/
def partialBit (a : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => partialBit a n ^^ a n

theorem full_path (a : Nat → Bool) (i : Nat) :
    (partialBit a i ^^ partialBit a (i+1)) = a i := by
  change (partialBit a i ^^ (partialBit a i ^^ a i)) = a i
  cases partialBit a i <;> cases a i <;> decide

#print axioms all_single
#print axioms triangle
#print axioms full_path
end AttainedPrismRank
