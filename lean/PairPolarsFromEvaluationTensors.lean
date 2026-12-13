/-!
At a fixed row selector, f is its equation and l is one polar column.
The two parities are the constant and the l coordinates of a tensor
representation after contraction. No summand has to be a rejected word.
-/
namespace PairPolarsFromEvaluationTensors

variable {α : Type}

def parity (s : List α) (f : α → Bool) : Bool :=
  match s with
  | [] => false
  | x :: xs => f x ^^ parity xs f

private theorem distribute (a b c d e z : Bool) :
    (((a && b) && (z ^^ c)) ^^ (((a && d) && z) ^^ (a && e))) =
      (((a && (b ^^ d)) && z) ^^ (a && ((b && c) ^^ e))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases z <;> rfl

private theorem reduceRow (s : List α) (f l : α → Bool) (a z : Bool) :
    parity s (fun y => ((a && f y) && (z ^^ l y))) =
      (((a && parity s f) && z) ^^ (a && parity s (fun y => f y && l y))) := by
  induction s with
  | nil => cases a <;> rfl
  | cons y ys ih =>
    simp only [parity, ih]
    exact distribute _ _ _ _ _ _

private theorem sameParity (s : List α) (f g : α → Bool) (h : ∀ x, f x = g x) :
    parity s f = parity s g := by
  induction s with
  | nil => rfl
  | cons x xs ih => rw [parity, parity, h, ih]

theorem contraction (S T : List α) (f l : α → Bool) (b z t : Bool)
    (hs : parity S f = b) (ht : parity T f = b)
    (hs' : parity S (fun x => f x && l x) = (b && z))
    (ht' : parity T (fun x => f x && l x) = (b && t)) :
    parity S (fun x => parity T (fun y => (f x && f y) && (l x ^^ l y))) =
      (b && (z ^^ t)) := by
  have row (x : α) :
      parity T (fun y => (f x && f y) && (l x ^^ l y)) =
      ((b && f x) && (t ^^ l x)) := by
    rw [reduceRow, ht, ht']
    cases b <;> cases t <;> cases f x <;> cases l x <;> rfl
  rw [sameParity S _ _ row, reduceRow, hs, hs']
  cases b <;> cases t <;> cases z <;> rfl

theorem recovery {ι : Type} (cols : List ι) (value polar : ι → Bool)
    (b : Bool) (each : ∀ i, value i = (b && polar i)) (total : parity cols polar = b) :
    parity cols value = b := by
  have h : parity cols value = (b && parity cols polar) := by
    clear total
    induction cols with
    | nil => cases b <;> rfl
    | cons i is ih =>
      rw [parity, parity, each, ih]
      cases b <;> rfl
  rw [h, total]
  cases b <;> rfl

#print axioms contraction
#print axioms recovery

end PairPolarsFromEvaluationTensors
