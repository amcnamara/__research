import PhysicalPnp.CubicEncodingPhase
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Correlation bounds for adaptive parity tests with phase-valued leaves. -/

namespace PhysicalPnp.PhaseLeafCount

open CubicEncoding (sign)
open scoped BigOperators

/-- The unnormalized signed excess of agreements over disagreements on a finite set. -/
def onSet (s : Finset X) (f g : X → Bool) : ℤ := ∑ x ∈ s, sign ((f x).xor (g x))

def correlation [Fintype X] (f g : X → Bool) : ℤ := onSet Finset.univ f g

def fiber (s : Finset X) (a : X → Bool) (b : Bool) := s.filter (fun x => a x = b)

private theorem split_sum (s : Finset X) (a : X → Bool) (low high : X → ℤ) :
    (∑ x ∈ s, if a x then high x else low x) =
      (∑ x ∈ fiber s a false, low x) + ∑ x ∈ fiber s a true, high x := by
  simp only [fiber, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : a x <;> simp [h]

private theorem split_correlations (s : Finset X) (f q a : X → Bool) :
    onSet s f q = onSet (fiber s a false) f q + onSet (fiber s a true) f q ∧
    onSet s f (fun x => (q x).xor (a x)) =
      onSet (fiber s a false) f q - onSet (fiber s a true) f q := by
  let v := fun x => sign ((f x).xor (q x))
  refine ⟨by simpa [onSet, v] using split_sum s a v v, ?_⟩
  have flip := split_sum s a v (fun x => -(v x))
  have signed (x : X) : sign ((f x).xor ((q x).xor (a x))) = if a x then -(v x) else v x := by
    dsimp only [v]
    cases f x <;> cases q x <;> cases a x <;> decide
  simpa only [onSet, signed, v, Finset.sum_neg_distrib, sub_eq_add_neg] using flip

/-- A branch test can be XORed into any allowed leaf output. Affine tests and quadratic
outputs satisfy this condition, including arbitrary constants in the tests. -/
def Closed (test : A → X → Bool) (phase : Q → X → Bool) : Prop :=
  ∀ q a, ∃ r, ∀ x, phase r x = (phase q x).xor (test a x)

/-- The same absolute *unnormalized* bound holds on either outcome of one test. -/
theorem fiber_bound (test : A → X → Bool) (phase : Q → X → Bool) (closed : Closed test phase)
    (s : Finset X) (f : X → Bool) (G : ℤ) (bound : ∀ q, |onSet s f (phase q)| ≤ G)
    (a : A) (b : Bool) (q : Q) : |onSet (fiber s (test a) b) f (phase q)| ≤ G := by
  obtain ⟨r, same⟩ := closed q a
  have original := abs_le.mp (bound q)
  have shifted := abs_le.mp (bound r)
  have split := split_correlations s f (phase q) (test a)
  rw [split.1] at original
  rw [funext same, split.2] at shifted
  cases b <;> apply abs_le.mpr <;> constructor <;> omega

inductive Tree (A Q : Type*) where
  | leaf (q : Q)
  | node (a : A) (low high : Tree A Q)

namespace Tree

def eval (test : A → X → Bool) (phase : Q → X → Bool) : Tree A Q → X → Bool
  | .leaf q, x => phase q x
  | .node a lo hi, x => if test a x then eval test phase hi x else eval test phase lo x

def leaves : Tree A Q → ℕ
  | .leaf _ => 1
  | .node _ lo hi => lo.leaves + hi.leaves

/-- Number of leaves followed by at least one input in the supplied finite set. -/
def reached (test : A → X → Bool) : Tree A Q → Finset X → ℕ
  | .leaf _, s => if s.Nonempty then 1 else 0
  | .node a lo hi, s =>
    reached test lo (fiber s (test a) false) + reached test hi (fiber s (test a) true)

private def first : Tree A Q → Q
  | .leaf q => q
  | .node _ lo _ => lo.first

theorem reached_le (t : Tree A Q) (test : A → X → Bool) (s : Finset X) :
    t.reached test s ≤ t.leaves := by
  induction t generalizing s with
  | leaf q => simp only [reached, leaves]; split <;> decide
  | node a lo hi l r => exact Nat.add_le_add (l _) (r _)

end Tree

private theorem node_score (test : A → X → Bool) (phase : Q → X → Bool) (s : Finset X)
    (f : X → Bool) (a : A) (lo hi : Tree A Q) :
    onSet s f ((Tree.node a lo hi).eval test phase) =
      onSet (fiber s (test a) false) f (lo.eval test phase) +
      onSet (fiber s (test a) true) f (hi.eval test phase) := by
  have h := split_sum s (test a) (fun x => sign ((f x).xor (lo.eval test phase x)))
    (fun x => sign ((f x).xor (hi.eval test phase x)))
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro x _
  cases choice : test a x <;> simp [Tree.eval, choice]

/-- Approximate outputs are included. Each nonempty leaf contributes at most G to the
absolute correlation of the whole tree. -/
theorem reached_bound_on (test : A → X → Bool) (phase : Q → X → Bool) (closed : Closed test phase)
    (s : Finset X) (f : X → Bool) (G : ℤ) (bound : ∀ q, |onSet s f (phase q)| ≤ G)
    (t : Tree A Q) : |onSet s f (t.eval test phase)| ≤ (t.reached test s : ℤ)*G := by
  induction t generalizing s with
  | leaf q =>
    by_cases ne : s.Nonempty
    · simpa [Tree.reached, Tree.eval, ne] using bound q
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [empty, Tree.reached, onSet]
  | node a lo hi l r =>
    rw [node_score]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := (add_le_add (l _ (fiber_bound test phase closed s f G bound a false))
                             (r _ (fiber_bound test phase closed s f G bound a true))).trans_eq
        (by simp [Tree.reached, add_mul])

theorem tree_bound [Fintype X] (test : A → X → Bool) (phase : Q → X → Bool) (closed : Closed test phase)
    (f : X → Bool) (G : ℤ) (bound : ∀ q, |correlation f (phase q)| ≤ G) (t : Tree A Q) :
    |correlation f (t.eval test phase)| ≤ (t.leaves : ℤ)*G :=
  (reached_bound_on test phase closed Finset.univ f G bound t).trans
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (t.reached_le test _))
      ((abs_nonneg _).trans (bound t.first)))

@[simp] theorem self_score (s : Finset X) (f : X → Bool) : onSet s f f = s.card := by
  simp [onSet, sign]

/-- Exact evaluation forces at least card(X)/G nonempty leaves, expressed without division. -/
theorem exact_reached_bound [Fintype X] (test : A → X → Bool) (phase : Q → X → Bool)
    (closed : Closed test phase) (f : X → Bool) (G : ℤ)
    (bound : ∀ q, |correlation f (phase q)| ≤ G) (t : Tree A Q)
    (correct : ∀ x, t.eval test phase x = f x) :
    (Fintype.card X : ℤ) ≤ (t.reached test Finset.univ : ℤ)*G := by
  simpa [funext correct] using reached_bound_on test phase closed Finset.univ f G bound t

theorem exact_leaf_bound [Fintype X] (test : A → X → Bool) (phase : Q → X → Bool)
    (closed : Closed test phase) (f : X → Bool) (G : ℤ) (bound : ∀ q, |correlation f (phase q)| ≤ G)
    (t : Tree A Q) (correct : ∀ x, t.eval test phase x = f x) :
    (Fintype.card X : ℤ) ≤ (t.leaves : ℤ)*G := by
  simpa [correlation, funext correct] using tree_bound test phase closed f G bound t


/-- Inputs consistent with an arbitrary list of tests and prescribed outcomes. -/
def cell (test : A → X → Bool) : List (A × Bool) → Finset X → Finset X
  | [], s => s
  | (a,b)::path, s => cell test path (fiber s (test a) b)

theorem path_bound (test : A → X → Bool) (phase : Q → X → Bool) (closed : Closed test phase)
    (s : Finset X) (f : X → Bool) (G : ℤ) (bound : ∀ q, |onSet s f (phase q)| ≤ G)
    (path : List (A × Bool)) (q : Q) : |onSet (cell test path s) f (phase q)| ≤ G := by
  induction path generalizing s with
  | nil => exact bound q
  | cons head tail ih => exact ih _ (fiber_bound test phase closed s f G bound head.1 head.2)

/-- Every region on which a single phase is exact contains at most G inputs, including
regions cut out by redundant tests. -/
theorem cell_card_bound [Fintype X] (test : A → X → Bool) (phase : Q → X → Bool)
    (closed : Closed test phase) (f : X → Bool) (G : ℤ) (bound : ∀ q, |correlation f (phase q)| ≤ G)
    (path : List (A × Bool)) (q : Q)
    (agree : ∀ x ∈ cell test path Finset.univ, phase q x = f x) :
    ((cell test path Finset.univ).card : ℤ) ≤ G := by
  let s := cell test path Finset.univ
  have same : onSet s f (phase q) = onSet s f f :=
    Finset.sum_congr rfl fun x hx => by rw [agree x hx]
  have h := path_bound test phase closed Finset.univ f G bound path q
  change |onSet s f (phase q)| ≤ G at h
  simpa [same] using h

/-- The piece lower bound also applies to overlapping covers by locally correct phase outputs. -/
theorem cover_bound [Fintype X] [Fintype I] (test : A → X → Bool) (phase : Q → X → Bool)
    (closed : Closed test phase) (f : X → Bool) (G : ℤ) (bound : ∀ q, |correlation f (phase q)| ≤ G)
    (paths : I → List (A × Bool)) (outputs : I → Q)
    (covers : ∀ x, ∃ i, x ∈ cell test (paths i) Finset.univ)
    (agrees : ∀ i, ∀ x ∈ cell test (paths i) Finset.univ, phase (outputs i) x = f x) :
    (Fintype.card X : ℤ) ≤ (Fintype.card I : ℤ)*G := by
  classical
  let pieces := fun i => cell test (paths i) Finset.univ
  have all : Finset.univ.biUnion pieces = Finset.univ := by
    ext x
    simpa [pieces] using covers x
  have card : (Fintype.card X : ℕ) ≤ ∑ i, (pieces i).card := by
    rw [← Finset.card_univ, ← all]
    exact Finset.card_biUnion_le
  calc
    (Fintype.card X : ℤ) ≤ ∑ i, ((pieces i).card : ℤ) := by
      rw [← Nat.cast_sum]; exact Int.ofNat_le.mpr card
    _ ≤ ∑ _ : I, G := Finset.sum_le_sum fun i _ => cell_card_bound test phase closed f G bound _ _ (agrees i)
    _ = _ := by simp

def mistakes (s : Finset X) (f g : X → Bool) : ℕ := (s.filter (fun x => f x ≠ g x)).card

theorem score_eq_card_sub_twice_errors (s : Finset X) (f g : X → Bool) :
    onSet s f g = (s.card : ℤ) - 2 * mistakes s f g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [onSet, mistakes]
  | @insert x s hx ih =>
    have split : onSet (insert x s) f g = sign ((f x).xor (g x)) + onSet s f g := Finset.sum_insert hx
    rw [split, ih]
    cases fx : f x <;> cases gx : g x <;>
      simp [mistakes, Finset.filter_insert, fx, gx, hx, sign] <;> omega

/-- If E inputs are classified incorrectly, the reachable-leaf lower bound loses 2E. -/
theorem error_leaf_tradeoff [Fintype X] (test : A → X → Bool) (phase : Q → X → Bool)
    (closed : Closed test phase) (f : X → Bool) (G : ℤ) (bound : ∀ q, |correlation f (phase q)| ≤ G)
    (t : Tree A Q) :
    (Fintype.card X : ℤ) ≤ (t.reached test Finset.univ : ℤ)*G +
      2 * mistakes Finset.univ f (t.eval test phase) := by
  have h := (abs_le.mp (reached_bound_on test phase closed Finset.univ f G bound t)).2
  rw [score_eq_card_sub_twice_errors, Finset.card_univ] at h
  omega


namespace Control

private abbrev Pair := Bool × Bool

private def test (_ : Unit) (x : Pair) := x.1
private def phase (q x : Pair) := (q.1 && x.1).xor (q.2 && x.2)
private def target (x : Pair) := x.1 && x.2

private theorem closed : Closed test phase := by
  rintro ⟨l,r⟩ _
  refine ⟨(!l,r), ?_⟩
  rintro ⟨x,y⟩
  cases l <;> cases r <;> cases x <;> cases y <;> rfl

private def exactTree : Tree Unit Pair := .node () (.leaf (false,false)) (.leaf (false,true))

/-- The AND of two bits realizes the bound with two affine-output leaves. -/
theorem two_leaves_suffice_and_are_needed :
    (∀ x, exactTree.eval test phase x = target x) ∧ exactTree.leaves = 2 ∧
      ∀ t : Tree Unit Pair, (∀ x, t.eval test phase x = target x) → 2 ≤ t.leaves := by
  refine ⟨by decide, rfl, fun t good => ?_⟩
  have bound := exact_leaf_bound test phase closed target 2 (by decide) t good
  have card : Fintype.card Pair = 4 := by decide
  rw [card] at bound
  omega

private def repeated : Tree Unit Pair :=
  .node () (.node () (.leaf (false,false)) (.leaf (true,true))) (.leaf (false,true))

example : repeated.leaves = 3 ∧ repeated.reached test Finset.univ = 2 ∧
    (∀ x, repeated.eval test phase x = target x) := by decide

end Control

end PhysicalPnp.PhaseLeafCount
