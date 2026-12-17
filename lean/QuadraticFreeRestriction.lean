import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

/-!
A four-corner test for degree-two conclusions in restricted proof systems.
The proof below needs a common unrefuted space for the four restrictions
at each chosen pair, but not one system for all pairs, nor any point
satisfying the restricted clauses.
-/

namespace QuadraticFreeRestriction

abbrev Cube (I : Type) := I → Bool
variable {I K X : Type} [DecidableEq I] [Field K]

def Const {Y : Type} (f : Y → K) : Prop := ∀ x y, f x = f y

def diff (i : I) (f : Cube I → K) (x : Cube I) : K :=
  f (Function.update x i true) - f (Function.update x i false)

def Quad (f : Cube I → K) : Prop := ∀ i j, Const (diff j (diff i f))

theorem flat [Fintype I] {f : Cube I → K} (h : ∀ i x, diff i f x = 0) :
    Const f := by
  have step (x : Cube I) (i : I) (b : Bool) : f (Function.update x i b) = f x := by
    have e := sub_eq_zero.mp (h i x)
    have hx : Function.update x i (x i) = x := Function.update_eq_self i x
    cases hb : x i <;> rw [hb] at hx <;> cases b <;> first
      | exact congrArg f hx
      | exact e.trans (congrArg f hx)
      | exact e.symm.trans (congrArg f hx)
  intro x y
  have change (s : Finset I) : ∀ z : Cube I, (∀ i ∉ s, z i = y i) → f z = f y := by
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      exact congrArg f (funext fun i => hz i (by simp))
    | @insert i s _ ih =>
      intro z hz
      rw [← step z i (y i)]
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Function.update_self _ _ _
      · simpa [Function.update, hji] using hz j (by simp [hji,hj])
  exact change Finset.univ x (by simp)

theorem constZero {Y : Type} {M : Submodule K (Y → K)} (live : (1 : Y → K) ∉ M)
    {f : Y → K} (c : Const f) (mem : f ∈ M) (x : Y) : f x = 0 := by
  by_contra h
  have e : (f x)⁻¹ • f = 1 := by
    ext y
    exact (congrArg (fun z => (f x)⁻¹ * z) (c y x)).trans (inv_mul_cancel₀ h)
  exact live (e ▸ M.smul_mem _ mem)

structure Corners (f : Cube I → K) (i j : I) where
  M : Submodule K (Cube I → K)
  live : (1 : Cube I → K) ∉ M
  freeze : Cube I → Cube I
  use : ∀ a b : Bool,
    (fun x => f (Function.update (Function.update (freeze x) j b) i a)) ∈ M

theorem quadraticZero [Fintype I] {M : Submodule K (Cube I → K)}
    (live : (1 : Cube I → K) ∉ M) {f} (h : f ∈ M) (q : Quad f)
    (checks : ∀ i j, Nonempty (Corners f i j)) : ∀ x, f x = 0 := by
  have second (i j : I) (x : Cube I) : diff j (diff i f) x = 0 := by
    obtain ⟨t⟩ := checks i j
    have mem : (fun y => diff j (diff i f) (t.freeze y)) ∈ t.M :=
      t.M.sub_mem (t.M.sub_mem (t.use true true) (t.use false true))
        (t.M.sub_mem (t.use true false) (t.use false false))
    rw [q i j x (t.freeze x)]
    exact constZero t.live (fun a b => q i j _ _) mem x
  have first (i : I) (x : Cube I) : diff i f x = 0 := by
    obtain ⟨t⟩ := checks i i
    have mem : (fun y => diff i f (t.freeze y)) ∈ t.M := by
      simpa only [Pi.sub_def, Function.update_idem, diff] using
        t.M.sub_mem (t.use true true) (t.use false true)
    have s := flat (second i)
    rw [s x (t.freeze x)]
    exact constZero t.live (fun a b => s _ _) mem x
  exact constZero live (flat first) h

/-- The mixed rule can use any collection of prior rows as premises,
    provided each restricts to a quadratic. All semantic consequences
    must vanish wherever those premises vanish. -/
structure Rules (K X : Type) [Field K] where
  ax : (X → K) → Prop
  mult : (X → K) → (X → K) → Prop
  low : (X → K) → Prop

inductive Proof (R : Rules K X) : (X → K) → Prop where
  | start {f} : R.ax f → Proof R f
  | add {f g} : Proof R f → Proof R g → Proof R (f + g)
  | scale (c : K) {f} : Proof R f → Proof R (c • f)
  | step {x f} : R.mult x f → Proof R f → Proof R (x * f)
  | semantic (F : Set (X → K)) {g} :
      (∀ f ∈ F, Proof R f) → (∀ f ∈ F, R.low f) →
      (∀ x, (∀ f ∈ F, f x = 0) → g x = 0) → Proof R g

structure Restrict (R : Rules K X) (I : Type) [DecidableEq I] where
  ρ : Cube I → X
  M : Submodule K (Cube I → K)
  live : (1 : Cube I → K) ∉ M
  given : ∀ f, R.ax f → f ∘ ρ ∈ M
  multiply : ∀ x f, R.mult x f → f ∘ ρ ∈ M → (x * f) ∘ ρ ∈ M
  degree : ∀ f, R.low f → Quad (f ∘ ρ)
  checks : ∀ f ∈ M, ∀ i j, Nonempty (Corners f i j)

variable [Fintype I] {R : Rules K X} (P : Restrict R I) {f : X → K}

theorem persist (h : Proof R f) : f ∘ P.ρ ∈ P.M := by
  induction h with
  | start ax => exact P.given _ ax
  | add _ _ ih jh => exact P.M.add_mem ih jh
  | scale c _ ih => exact P.M.smul_mem c ih
  | step ok _ ih => exact P.multiply _ _ ok ih
  | @semantic F g _ low valid ih =>
    have e : g ∘ P.ρ = 0 := by
      ext x
      apply valid
      intro u hu
      exact quadraticZero P.live (ih u hu) (P.degree _ (low u hu)) (P.checks _ (ih u hu)) x
    rw [e]
    exact P.M.zero_mem

include P in
theorem noRefutation : ¬ Proof R 1 := by
  intro h
  exact P.live (persist P h)

theorem vanishes (h : Proof R f) (low : R.low f) (x : Cube I) :
    f (P.ρ x) = 0 :=
  quadraticZero P.live (persist P h) (P.degree f low) (P.checks _ (persist P h)) x

#print axioms quadraticZero
#print axioms persist
#print axioms noRefutation
#print axioms vanishes

end QuadraticFreeRestriction
