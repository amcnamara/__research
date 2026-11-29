import Std

/-! Homogeneous normalization of arbitrary finite sums of Boolean witness products. -/
namespace HomogeneousProjectiveScores

/-- Only these arithmetic identities are needed. They hold in every prime field. -/
structure Ops (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  comm : ∀ a b, mul a b = mul b a
  distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

variable {K ι : Type} (R : Ops K)

private theorem exchange (a b c d : K) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  calc
    _ = R.mul a (R.mul (R.mul b c) d) := by rw [R.assoc a b _, R.assoc b c d]
    _ = R.mul a (R.mul (R.mul c b) d) := by rw [R.comm b c]
    _ = _ := by rw [R.assoc a c _, R.assoc c b d]

def product (v : ι → K) : List ι → K
  | [] => R.one
  | i :: sites => R.mul (v i) (product v sites)

def score (sites : List ι) (entry : ι → Bool → K) : List (ι → Bool) → K
  | [] => R.zero
  | w :: words => R.add (product R (fun i => entry i (w i)) sites) (score sites entry words)

theorem factorProduct (sites : List ι) (a b : ι → K) :
    product R (fun i => R.mul (a i) (b i)) sites =
      R.mul (product R a sites) (product R b sites) := by
  induction sites with
  | nil => exact (R.one_mul _).symm
  | cons i tail ih =>
    simp only [product, ih]
    exact exchange R _ _ _ _

/-- Multiplying both entries of every site by its scale multiplies the entire score by their product. -/
theorem restoreScore (sites : List ι) (words : List (ι → Bool)) (scale : ι → K)
    (normal : ι → Bool → K) :
    score R sites (fun i bit => R.mul (scale i) (normal i bit)) words =
      R.mul (product R scale sites) (score R sites normal words) := by
  induction words with
  | nil => exact (R.mul_zero _).symm
  | cons w ws ih =>
    simp only [score, ih, factorProduct]
    exact (R.distrib _ _ _).symm

private theorem zeroProduct (sites : List ι) (scale : ι → K)
    (hit : ∃ j, j ∈ sites ∧ scale j = R.zero) : product R scale sites = R.zero := by
  induction sites with
  | nil => simp at hit
  | cons i tail ih =>
    obtain ⟨j, member, zero⟩ := hit
    rcases List.mem_cons.mp member with eq | rest
    · subst j; simp only [product, zero, R.zero_mul]
    · simp only [product, ih ⟨j, rest, zero⟩, R.mul_zero]

/-- A zero homogeneous pair at any queried site gives the correct scalar with no oracle call. -/
theorem zeroSite (sites : List ι) (words : List (ι → Bool)) (scale : ι → K)
    (normal : ι → Bool → K) (hit : ∃ j, j ∈ sites ∧ scale j = R.zero) :
    score R sites (fun i bit => R.mul (scale i) (normal i bit)) words = R.zero := by
  rw [restoreScore, zeroProduct R sites scale hit, R.zero_mul]

end HomogeneousProjectiveScores
