import Mathlib.Tactic

namespace ThirdPinnedSelector

/- The three coefficients at each unpinned external selector sum to zero.
   In the application K = ZMod 2. At the low trial the triple reads 011,
   at the high trial 101 and after the proposed edit 001. -/
theorem triggerCharge {D K : Type*} [Fintype D] [Field K]
    (u v w base low high : D → K)
    (even : ∀ i, u i + v i + w i = 0)
    (pinned : ∀ i, low i * (v i + w i) = 0)
    (cross : ∑ i, (high i - base i) * u i = 0)
    (change : ∑ i, base i * ((u i + w i) - w i) ≠ 0) :
    (∑ i, low i * u i) = 0 ∧
    (∑ i, high i * u i) = (∑ i, base i * u i) ∧
    (∑ i, high i * u i) ≠ 0 := by
  have gone : ∀ i, low i * u i = 0 := by
    intro i
    linear_combination low i * even i - pinned i
  have paid : (∑ i, high i * u i) = ∑ i, base i * u i := by
    apply sub_eq_zero.mp
    simpa only [sub_mul, Finset.sum_sub_distrib] using cross
  refine ⟨Finset.sum_eq_zero (fun i _ => gone i), paid, ?_⟩
  rw [paid]
  simpa using change

/-- Hidden forms whose value is determined throughout the current affine trials. -/
def fixedOn {V K : Type*} [Field K] (R : Submodule K (V → K)) (s : Set V) :
    Submodule K (V → K) where
  carrier := {f | f ∈ R ∧ ∀ x ∈ s, ∀ y ∈ s, f x = f y}
  zero_mem' := ⟨R.zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, cf⟩ ⟨hg, cg⟩
    exact ⟨R.add_mem hf hg, fun x hx y hy => by
      simp only [Pi.add_apply, cf x hx y hy, cg x hx y hy]⟩
  smul_mem' := by
    rintro k f ⟨hf, cf⟩
    exact ⟨R.smul_mem k hf, fun x hx y hy => by simp only [Pi.smul_apply, cf x hx y hy]⟩

/-- A charge constant on a child, with opposite witnesses at the parent,
    buys strict progress without identifying the charge computationally. -/
theorem gain {V K : Type*} [Fintype V] [Field K] (R : Submodule K (V → K))
    {parent child : Set V} (le : child ⊆ parent) {f : V → K} (hf : f ∈ R)
    (fixed : ∀ x ∈ child, ∀ y ∈ child, f x = f y)
    {a b : V} (ha : a ∈ parent) (hb : b ∈ parent) (diff : f a ≠ f b) :
    Module.finrank K (fixedOn R parent) < Module.finrank K (fixedOn R child) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine ⟨?_, ?_⟩
  · intro g hg
    exact ⟨hg.1, fun x hx y hy => hg.2 x (le hx) y (le hy)⟩
  · intro rev
    have mem : f ∈ fixedOn R child := ⟨hf, fixed⟩
    exact diff ((rev mem).2 a ha b hb)

#print axioms triggerCharge
#print axioms gain

end ThirdPinnedSelector
