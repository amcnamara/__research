namespace CrossedNumberedDirections

/-- flip=true means the displayed indicator stores the complement.
    sign=true means its coefficient in the proposed sum is positive. -/
def term (sign flip bit : Bool) : Int :=
  if flip == bit then 0 else if sign then 1 else -1

def same (sign flip : Bool) := sign != flip

def agrees (q : Int) (s f t g : Bool) : Prop :=
  ∃ rest : Int,
    (rest + term s f true + term t g false) % q = 0 ∧
    (rest + term s f false + term t g true) % q = 0

/-- The unobserved remainder can vary with the row, the prime, and the pair. -/
theorem edge (q : Int) (p : q = 3 ∨ q = 5)
    (s f t g : Bool) (h : agrees q s f t g) :
    same s f = same t g := by
  obtain ⟨r, a, b⟩ := h
  rcases p with rfl | rfl <;> cases s <;> cases f <;> cases t <;> cases g <;>
    simp [same, term] at * <;> omega

variable {ι : Type}

inductive Reached (near : ι → ι → Int → Prop) (root : ι) : ι → Prop where
  | base : Reached near root root
  | step {i j : ι} {q : Int} (r : Reached near root i)
      (p : q = 3 ∨ q = 5) (e : near i j q) : Reached near root j

/-- A path can change fields arbitrarily often. -/
theorem transport (near : ι → ι → Int → Prop) (root : ι) (s flip : ι → Bool)
    (test : ∀ i j q, near i j q → agrees q (s i) (flip i) (s j) (flip j))
    {v : ι} (seen : Reached near root v) :
    same (s root) (flip root) = same (s v) (flip v) := by
  induction seen with
  | base => rfl
  | step r p e ih => exact ih.trans (edge _ p _ _ _ _ (test _ _ _ e))

theorem oriented (near : ι → ι → Int → Prop) (root : ι) (s flip : ι → Bool)
    (test : ∀ i j q, near i j q → agrees q (s i) (flip i) (s j) (flip j))
    (unit : s root = true) (covers : ∀ v, Reached near root v) (v : ι) :
    s v = (flip root == flip v) := by
  have a := transport near root s flip test (covers v)
  rw [unit] at a
  cases hr : flip root <;> cases hv : flip v <;> cases hs : s v <;>
    simp [hr, hv, hs, same] at *

#print axioms edge
#print axioms transport
#print axioms oriented

end CrossedNumberedDirections
