import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-! The public reader reduction. The same two-image calculation will
price the prefix hashes and the extractor's measured queries. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

abbrev Bit := ZMod 2
abbrev Word (I : Type) := I → Bit
abbrev Bits (n : ℕ) := Word (Fin n)

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

theorem cases_bit (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

@[simp] theorem twice (b : Bit) : b+b = 0 := by
  have h := add_neg_cancel b
  rwa [ZMod.neg_eq_self_mod_two] at h

@[simp] theorem twice_word {I} (b : Word I) : b+b = 0 := by
  funext i
  exact twice (b i)

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]
@[simp] theorem sign_sq (b : Bit) : sign b * sign b = 1 := by
  rcases cases_bit b with rfl|rfl <;> simp

theorem sign_add (b c : Bit) : sign (b+c) = sign b * sign c := by
  rcases cases_bit b with rfl|rfl <;> rcases cases_bit c with rfl|rfl <;> simp

theorem sign_range (b : Bit) : sign b = 1 ∨ sign b = -1 := by
  rcases cases_bit b with rfl|rfl <;> simp

theorem expect_pair {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← univ_product_univ, expect_product]

theorem avg_shift {A : Type} [Fintype A] [AddCommGroup A] (a : A) (f : A → ℝ) :
    (𝔼 x, f (x+a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ f (fun _ => rfl)

/-- Uniformity from translation symmetry, without counting the fibres. -/
theorem translate_uniform {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    [AddCommGroup B] (p : A → B)
    (shift : ∀ y, ∃ e : Equiv.Perm A, ∀ a, p (e a) = p a + y)
    (f : B → ℝ) : (𝔼 x, f (p x)) = 𝔼 y, f y := by
  have h (y : B) : (𝔼 x, f (p x)) = 𝔼 x, f (p x+y) := by
    obtain ⟨e,he⟩ := shift y
    symm
    exact Fintype.expect_equiv e _ (fun x => f (p x)) (by intro x; exact congrArg f (he x).symm)
  calc
    (𝔼 x, f (p x)) = 𝔼 y, 𝔼 x, f (p x+y) := by
      simp_rw [← h]
      exact (Fintype.expect_const _).symm
    _ = 𝔼 y, f y := by
      rw [expect_comm]
      have he (x : A) : (𝔼 y, f (p x + y)) = 𝔼 y, f y :=
        Fintype.expect_equiv (Equiv.addLeft (p x)) _ _ (fun _ => rfl)
      simp_rw [he]
      exact Fintype.expect_const _

theorem onto_uniform {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A]
    [AddCommGroup B] (p : A → B) (lin : ∀ a b, p (a+b) = p a + p b)
    (surj : Function.Surjective p) (f : B → ℝ) :
    (𝔼 x, f (p x)) = 𝔼 y, f y := by
  refine translate_uniform p (fun y => ?_) f
  obtain ⟨b,rfl⟩ := surj y
  exact ⟨Equiv.addRight b, fun a => lin a b⟩

variable {I J : Type} [Fintype I] [Fintype J]

def inner (x y : Word I) : Bit := ∑ i, x i * y i

theorem inner_add (x y z : Word I) : inner (x+y) z = inner x z + inner y z := by
  simp [inner,add_mul,sum_add_distrib]

theorem inner_add' (x y z : Word I) : inner x (y+z) = inner x y + inner x z := by
  simp [inner,mul_add,sum_add_distrib]

abbrev Rows (I J : Type) := Word J × (I → Word J)

def eval (r : Rows I J) (x : Word I) : Word J :=
  fun j => r.1 j + ∑ i, x i * r.2 i j

theorem eval_add (a b : Rows I J) (x : Word I) :
    eval (a+b) x = eval a x + eval b x := by
  funext j
  simp [eval,mul_add,sum_add_distrib,add_add_add_comm]

@[simp] theorem eval_const (y : Word J) (x : Word I) :
    eval (y,0) x = y := by
  funext j
  simp [eval]

variable [DecidableEq I] [DecidableEq J]

theorem eval_uniform (x : Word I) (f : Word J → ℝ) :
    (𝔼 r : Rows I J, f (eval r x)) = 𝔼 y, f y :=
  onto_uniform (fun r => eval r x) (fun a b => eval_add a b x)
    (fun y => ⟨(y,0),eval_const y x⟩) f

theorem eval_pair (x y : Word I) (ne : x ≠ y) (f : Word J × Word J → ℝ) :
    (𝔼 r : Rows I J, f (eval r x,eval r y)) = 𝔼 z, f z := by
  refine onto_uniform (fun r : Rows I J => (eval r x, eval r y))
    (by intro a b; simp only [eval_add]; rfl) ?_ f
  rintro ⟨u,v⟩
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact ne (funext h)
  have h (a : Word I) (w : Word J) :
      eval (w, fun j => if j=i then u+v else 0) a =
      fun k => w k + a i * (u k + v k) := by
    funext k
    dsimp [eval]
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rcases cases_bit (x i) with hx|hx <;> rcases cases_bit (y i) with hy|hy
  · exact (hi (hx.trans hy.symm)).elim
  · refine ⟨(u, fun j => if j=i then u+v else 0), ?_⟩
    dsimp only
    rw [h,h,hx,hy]
    apply Prod.ext <;> funext k <;> simp [← add_assoc]
  · refine ⟨(v, fun j => if j=i then u+v else 0), ?_⟩
    dsimp only
    rw [h,h,hx,hy]
    apply Prod.ext <;> funext k <;> simp [add_left_comm]
  · exact (hi (hx.trans hy.symm)).elim

@[simp] theorem word_card : Fintype.card (Word I) = 2^Fintype.card I := by
  rw [Fintype.card_fun, ZMod.card]

#print axioms eval_pair
end
end PublicExtraction
