import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/- A reply need only miss the pair. The three different Fourier characters
   all matter, and the chooser may give different replies on different inputs.
   Input locality and the lower bound on the three supports are hypotheses. -/
namespace AllSafeReplies
open Finset

abbrev Word (V : Type) := V → Bool
variable {V : Type} [DecidableEq V]

def flip (i : V) (x : Word V) : Word V := fun j => if j = i then !(x j) else x j

theorem twice (i : V) (x : Word V) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

def transfer (i : V) : Word V ≃ Word V := ⟨flip i,flip i,twice i,twice i⟩

def Reads (s : Finset V) (f : Word V → ℝ) :=
  ∀ x y : Word V, (∀ i ∈ s, x i = y i) → f x = f y

inductive Low (t : ℕ) : (Word V → ℝ) → Prop
| one {f} (s : Finset V) (bound : #s ≤ t) (value : Reads s f) : Low t f
| add {f g} (first : Low t f) (second : Low t g) : Low t (fun x => f x + g x)

variable {f g : Word V → ℝ} {t u k : ℕ}

theorem times (a : Low t f) (b : Low u g) :
    Low (t+u) (fun x => f x * g x) := by
  induction a with
  | add p q ih jh =>
    simp only [add_mul]
    exact .add ih jh
  | one s small loc =>
    induction b with
    | add p q ih jh =>
      simp only [mul_add]
      exact .add ih jh
    | one l small' loc' =>
      refine .one (s ∪ l) ((card_union_le _ _).trans (Nat.add_le_add small small')) ?_
      intro x y eq
      dsimp only
      rw [loc x y (fun i h => eq i (mem_union_left _ h)),
        loc' x y (fun i h => eq i (mem_union_right _ h))]

theorem monomial (c : ℝ) (m : ℕ) (l : List (Word V → ℝ))
    (b : ∀ h ∈ l, Low m h) :
    Low (m*l.length) (fun x => c * (l.map fun h => h x).prod) := by
  induction l with
  | nil =>
    refine .one ∅ (by simp) ?_
    intro x y _
    simp
  | cons h l ih =>
    have head := b h (by simp)
    have tail := ih (fun z hz => b z (by simp [hz]))
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.prod_cons,
      ←mul_assoc]
    have hh := times tail head
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

def Dense (k : ℕ) (a : Word V → Bool) :=
  ∃ D : Finset V, k ≤ #D ∧ ∀ i ∈ D, ∀ x, a (flip i x) = !(a x)

def term (b : Bool) (p : ℝ) := if b then -p else p

variable [Fintype V] {a b : Word V → Bool}

theorem cancel (d : Dense k a) (l : t < k) (small : Low t f) :
    ∑ x, term (a x) (f x) = 0 := by
  induction small with
  | add p q ih jh =>
    have h (z : Bool) (r s : ℝ) : term z (r+s) = term z r + term z s := by
      cases z <;> simp [term,add_comm]
    simp only [h,sum_add_distrib,ih,jh,add_zero]
  | @one F s sz dep =>
    obtain ⟨D,sz',changes⟩ := d
    obtain ⟨i,hi,out⟩ := not_subset.mp (show ¬D ⊆ s from fun h =>
      (Nat.not_le.mpr l) (sz'.trans ((card_le_card h).trans sz)))
    have z x : F (flip i x) = F x := by
      apply dep
      intro j hj
      have ne : j ≠ i := fun e => out (e ▸ hj)
      simp [flip,ne]
    have h : (∑ x, term (a x) (F x)) = -(∑ x, term (a x) (F x)) := by
      conv => lhs; rw [← (transfer i).sum_comp (fun x => term (a x) (F x))]
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro x _
      change term (a (flip i x)) (F (flip i x)) = -term (a x) (F x)
      rw [changes i hi,z]
      cases a x <;> simp [term]
    exact eq_zero_of_neg_eq h.symm

def retained (a b : Bool) (p : ℝ) := if a || b then p else 0

theorem identity (x y : Bool) (p : ℝ) :
    4 * retained x y p = 3*p - term x p - term y p - term (xor x y) p := by
  cases x <;> cases y <;> simp [term,retained] <;> ring

theorem perReply (i : Dense k a) (j : Dense k b) (both : Dense k (fun x => xor (a x) (b x)))
    (l : t < k) (small : Low t f) :
    4 * (∑ x, retained (a x) (b x) (f x)) = 3 * ∑ x, f x := by
  simp only [mul_sum,identity,sum_sub_distrib,cancel i l small,cancel j l small,
    cancel both l small,sub_zero]

theorem aggregate {R : Type} [Fintype R]
    (u v : R → Word V → Bool) (p : R → Word V → ℝ)
    (d : ∀ i, Dense k (u i) ∧ Dense k (v i) ∧ Dense k (fun x => xor (u i x) (v i x)))
    (l : t < k) (small : ∀ i, Low t (p i)) :
    4 * (∑ x, ∑ i, retained (u i x) (v i x) (p i x)) = 3 * ∑ x, ∑ i, p i x := by
  rw [sum_comm, mul_sum, sum_comm (f := fun x i => p i x), mul_sum]
  apply sum_congr rfl
  intro i _
  exact perReply (d i).1 (d i).2.1 (d i).2.2 l (small i)

/-- A reader may choose each address and output based on all earlier answers.
    The depth index is a worst-case limit, including premature exits. -/
inductive Tree (I R : Type) : ℕ → Type
| leaf {d : ℕ} (r : R) : Tree I R d
| ask {d : ℕ} (i : I) (l r : Tree I R d) : Tree I R (d+1)

def eval {I R : Type} (bits : I → Word V → Bool) (x : Word V) :
    {d : ℕ} → Tree I R d → R
  | _, .leaf r => r
  | _, .ask i left right => if bits i x then eval bits x right else eval bits x left

omit [Fintype V] in
theorem tree {I R : Type} {d : ℕ} (bits : I → Word V → Bool)
    (cost : ∀ i b, Low t (fun x => if bits i x = b then 1 else 0))
    (T : Tree I R d) (pay : R → ℝ) :
    Low (t*d) (fun x => pay (eval bits x T)) := by
  induction T with
  | leaf =>
    refine .one ∅ (by simp) ?_
    intro x y _
    rfl
  | @ask d i l r ih jh =>
    have a := times ih (cost i false)
    have b := times jh (cost i true)
    rw [Nat.mul_succ]
    convert Low.add a b using 1
    funext x
    cases hx : bits i x <;> simp [eval,hx]

#print axioms tree
#print axioms times
#print axioms monomial
#print axioms cancel
#print axioms perReply
#print axioms aggregate
end AllSafeReplies
