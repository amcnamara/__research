import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
A filtered basis over the reading monomials implies exact transfer of
a second test, even if this test contains nonlinear gates. The filtration
and the basis are hypotheses. The test is closed at the *whole* cap
before clipping, so a high-degree cancellation can still matter.
-/

namespace OldReadingRanks

variable {K X Y J : Type} [Field K]

structure Layers (K X : Type) [Field K] where
  level : ℕ → Submodule K (X → K)
  mono : ∀ {i j}, i ≤ j → level i ≤ level j
  prod : ∀ {i j f g}, f ∈ level i → g ∈ level j → f * g ∈ level (i + j)

/-- Stability under multiplication by a polynomial with enough room.
    In polynomial calculus this follows by distributing into monomials. -/
def Closed (A : Layers K X) (d : ℕ) (M : Submodule K (X → K)) : Prop :=
  ∀ {f g i j}, f ∈ M → f ∈ A.level i → g ∈ A.level j → i + j ≤ d → f * g ∈ M

structure Closure (A : Layers K X) (d : ℕ) (E : Set (X → K)) (M : Submodule K (X → K)) :
    Prop where
  closed : Closed A d M
  seeds : ∀ f ∈ E, f ∈ M
  least : ∀ L : Submodule K (X → K), Closed A d L → (∀ f ∈ E, f ∈ L) → M ≤ L

variable [Fintype J] [DecidableEq J]

/-- A is the full set of coordinates including fresh auxiliaries. B sees
    just the readings and those auxiliaries. M is the line space before
    imposing the new test. Coefficients are relative to the filtered basis.
    A coefficient above its weight budget must be zero. -/
structure Frame (A : Layers K X) (B : Layers K Y) (d : ℕ)
    (M : Submodule K (X → K)) (J : Type) [Fintype J] [DecidableEq J] where
  pull : (Y → K) →ₗ[K] (X → K)
  pullMul : ∀ f g, pull (f * g) = pull f * pull g
  pullLow : ∀ {f r}, f ∈ B.level r → pull f ∈ A.level r
  wt : J → ℕ
  p : J → (X → K)
  atom : ∀ j, p j ∈ A.level (wt j)
  start : J
  unit : p start = 1
  startWt : wt start = 0
  coeff : J → (X → K) →ₗ[K] (Y → K)
  kill : ∀ {f}, f ∈ M → ∀ j, coeff j f = 0
  bound : ∀ {f r}, f ∈ A.level r → r ≤ d → ∀ j,
    coeff j f = 0 ∨ ∃ s, wt j + s ≤ r ∧ coeff j f ∈ B.level s
  recover : ∀ {f}, f ∈ A.level d →
    f - ∑ j, p j * pull (coeff j f) ∈ M
  pick : ∀ {g s}, g ∈ B.level s → ∀ j, wt j + s ≤ d →
    ∀ i, coeff i (p j * pull g) = if i = j then g else 0

variable {A : Layers K X} {B : Layers K Y} {d : ℕ}
  {M : Submodule K (X → K)} {N : Submodule K (Y → K)}

namespace Frame

variable (C : Frame A B d M J)

/-- All coefficients, including those of nonconstant basis elements,
    belong to the test closure. -/
def allIn (N : Submodule K (Y → K)) : Submodule K (X → K) where
  carrier := {f | ∀ i, C.coeff i f ∈ N}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by rw [map_add]; exact N.add_mem (hx i) (hy i)
  smul_mem' a x hx i := by rw [map_smul]; exact N.smul_mem a (hx i)

lemma oldInside (N : Submodule K (Y → K)) : M ≤ C.allIn N := by
  intro f hf j
  rw [C.kill hf j]
  exact N.zero_mem

lemma onePiece {q s} (hq : q ∈ N) (hs : q ∈ B.level s) (j : J)
    (hj : C.wt j + s ≤ d) : C.p j * C.pull q ∈ C.allIn N := by
  intro i
  rw [C.pick hs j hj i]
  split
  · exact hq
  · exact N.zero_mem

lemma readBack {q} (hs : q ∈ B.level d) : C.pull q ∈ C.allIn N ↔ q ∈ N := by
  have he : C.wt C.start + d ≤ d := by simp [C.startWt]
  constructor
  · intro h
    have hz := C.pick hs C.start he C.start
    simp only [C.unit, one_mul, if_true] at hz
    rw [← hz]
    exact h C.start
  · intro h
    simpa only [C.unit, one_mul] using C.onePiece h hs C.start he

/-- Expand before multiplying. The discarded line has the same room as
    the parent. No product with a high-degree derivation is used. -/
lemma expand (old : Closed A d M) {f g r s} (hf : f ∈ A.level r) (hg : g ∈ A.level s)
    (room : r + s ≤ d) {D : Submodule K (X → K)} (sub : M ≤ D)
    (part : ∀ j t, C.wt j + t ≤ r → C.coeff j f ∈ B.level t →
      C.p j * C.pull (C.coeff j f) * g ∈ D) : f * g ∈ D := by
  have hrd : r ≤ d := by omega
  have hs : (∑ j, C.p j * C.pull (C.coeff j f)) ∈ A.level r := by
    refine (A.level r).sum_mem fun j _ => ?_
    rcases C.bound hf hrd j with h | ⟨_, hj, hc⟩
    · simp [h]
    · exact A.mono hj (A.prod (C.atom j) (C.pullLow hc))
  have hm := sub (old (C.recover (A.mono hrd hf)) ((A.level r).sub_mem hf hs) hg room)
  rw [sub_mul, Finset.sum_mul] at hm
  have hn : (∑ j, C.p j * C.pull (C.coeff j f) * g) ∈ D := by
    refine D.sum_mem fun j _ => ?_
    rcases C.bound hf hrd j with h | ⟨t, hj, hc⟩
    · simp [h]
    · exact part j t hj hc
  simpa only [sub_add_cancel] using D.add_mem hm hn

lemma byTest (old : Closed A d M) (test : Closed B d N)
    {f q r s} (hf : f ∈ A.level r) (hq : q ∈ N) (hs : q ∈ B.level s)
    (room : r + s ≤ d) : f * C.pull q ∈ C.allIn N := by
  apply C.expand old hf (C.pullLow hs) room (C.oldInside N)
  intro j t ht h
  rw [mul_assoc, ← C.pullMul]
  apply C.onePiece _ (B.prod h hs) j (by omega)
  rw [mul_comm]
  exact test hq hs h (by omega)

/-- A mixed multiplication creates no coefficient outside the
    stand-alone test closure. -/
theorem stable (old : Closed A d M) (test : Closed B d N) :
    Closed A d (C.allIn N) := by
  intro f g r s cf hf hg room
  apply C.expand old hf hg room (C.oldInside N)
  intro j t ht h
  rw [mul_right_comm]
  exact C.byTest old test (A.prod (C.atom j) hg) (cf j) h (by omega)

def joint (E : Set (Y → K)) : Set (X → K) :=
  {f | f ∈ M ∨ ∃ q ∈ E, C.pull q = f}

lemma keepTest {E : Set (Y → K)} {W : Submodule K (X → K)}
    (test : Closure B d E N) (full : Closure A d (C.joint E) W) :
    ∀ f ∈ N, C.pull f ∈ W := by
  have h : N ≤ W.comap C.pull := by
    apply test.least
    · intro f g i j hf hi hj room
      change C.pull (f * g) ∈ W
      rw [C.pullMul]
      exact full.closed hf (C.pullLow hi) (C.pullLow hj) room
    · intro f h
      exact full.seeds _ (Or.inr ⟨f, h, rfl⟩)
  exact fun f hf => h hf

/-- Exact factorization at all layers of a single cap. -/
theorem coefficientTest {E : Set (Y → K)} {W : Submodule K (X → K)}
    (old : Closed A d M) (test : Closure B d E N) (full : Closure A d (C.joint E) W)
    (budget : ∀ q ∈ E, q ∈ B.level d)
    {f} (hf : f ∈ A.level d) :
    f ∈ W ↔ ∀ j, C.coeff j f ∈ N := by
  constructor
  · have hw : W ≤ C.allIn N := by
      apply full.least _ (C.stable old test.closed)
      rintro g (h | ⟨q,h,rfl⟩)
      · exact C.oldInside N h
      · exact (C.readBack (budget q h)).mpr (test.seeds _ h)
    exact fun h => hw h
  · intro h
    have hm : f - ∑ j, C.p j * C.pull (C.coeff j f) ∈ W :=
      full.seeds _ (Or.inl (C.recover hf))
    have hs : (∑ j, C.p j * C.pull (C.coeff j f)) ∈ W := by
      refine W.sum_mem fun j _ => ?_
      rcases C.bound hf (le_refl _) j with e | ⟨_, hj, hc⟩
      · simp [e]
      · rw [mul_comm]
        exact full.closed (C.keepTest test full _ (h j))
          (C.pullLow hc) (C.atom j) (by omega)
    simpa only [sub_add_cancel] using W.add_mem hm hs

/-- Coupling the old source to a nonlinear test adds no consequences
    on the readings and fresh variables through the cap. -/
theorem noExtraTest {E : Set (Y → K)} {W : Submodule K (X → K)}
    (old : Closed A d M) (test : Closure B d E N) (full : Closure A d (C.joint E) W)
    (budget : ∀ q ∈ E, q ∈ B.level d)
    {q} (hq : q ∈ B.level d) :
    C.pull q ∈ W ↔ q ∈ N := by
  rw [C.coefficientTest old test full budget (C.pullLow hq)]
  exact C.readBack hq

#print axioms stable
#print axioms coefficientTest
#print axioms noExtraTest

end Frame
end OldReadingRanks
