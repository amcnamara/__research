import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Range

/-!
Finite data for the deterministic safe-prohibition caller. Numbers, including
addresses, have unary cost. The data universe is closed, so even a program
literal cannot be a function, a proposition, or a stream.
-/
namespace SafeFind

class inductive Wire : Type → Type 1 where
  | num : Wire Nat
  | flag : Wire Bool
  | arr {A : Type} (f : Wire A) : Wire (List A)
  | pack {A B : Type} (f : Wire A) (g : Wire B) : Wire (A × B)

attribute [instance] Wire.num Wire.flag

variable {A B C : Type} [Wire A] [Wire B] [Wire C]

instance [f : Wire A] : Wire (List A) := .arr f
instance [f : Wire A] [g : Wire B] : Wire (A × B) := .pack f g

def wt {X : Type} [c : Wire X] : X → ℕ := match c with
  | .num => fun n => n
  | .flag => fun _ => 1
  | @Wire.arr X f => fun l => (l.map (fun a => @wt X f a + 1)).sum
  | @Wire.pack X Y f g => fun p => @wt X f p.1 + @wt Y g p.2

@[simp] theorem wt_num (n : ℕ) : wt n = n := rfl
@[simp] theorem wt_flag (b : Bool) : wt b = 1 := rfl
@[simp] theorem wt_pair (a : A) (b : B) : wt (a,b) = wt a + wt b := rfl
@[simp] theorem wt_nil : wt ([] : List A) = 0 := rfl
@[simp] theorem wt_cons (a : A) (l : List A) : wt (a::l) = wt a + 1 + wt l := rfl

@[simp] theorem wt_append (l r : List A) : wt (l ++ r) = wt l + wt r := by
  induction l <;> simp_all [Nat.add_assoc]

theorem wt_le_of_mem {l : List A} {a : A} (h : a ∈ l) : wt a + 1 ≤ wt l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.mem_cons] at h
    rw [wt_cons]
    rcases h with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem length_le_wt (l : List A) : l.length ≤ wt l := by
  induction l <;> simp only [List.length_cons,List.length_nil,wt_cons,wt_nil] <;> omega

theorem wt_le_of_all {l : List A} {r : ℕ} (h : ∀ a ∈ l, wt a ≤ r) :
    wt l ≤ l.length * (r+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    rw [wt_cons,List.length_cons,Nat.succ_mul]
    have := ih h.2
    omega

omit [Wire A] in
theorem wt_map_le (l : List A) (f : A → B) (r : ℕ)
    (h : ∀ a ∈ l, wt (f a) ≤ r) : wt (l.map f) ≤ l.length * (r+1) := by
  simpa only [List.length_map] using wt_le_of_all (l:=l.map f) (r:=r) (by
    simpa only [List.forall_mem_map])

theorem wt_take (n : ℕ) (l : List A) : wt (l.take n) ≤ wt l := by
  have := wt_append (l.take n) (l.drop n)
  rw [List.take_append_drop] at this
  omega

theorem wt_flat (l : List (List A)) : wt l.flatten ≤ wt l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatten_cons, wt_append, wt_cons]
    omega

theorem wt_word (l : List Bool) : wt l = 2*l.length := by
  induction l <;> simp only [List.length_cons,List.length_nil,wt_cons,wt_nil,wt_flag]
  omega

/-- Closed syntax for polynomial majorants. -/
inductive Bound where
  | arg
  | fix (n : ℕ)
  | add (p q : Bound)
  | mul (p q : Bound)

namespace Bound

instance : Add Bound := ⟨.add⟩
instance : Mul Bound := ⟨.mul⟩
instance (n : ℕ) : OfNat Bound n := ⟨.fix n⟩

def eval : Bound → ℕ → ℕ
  | arg, n => n
  | fix k, _ => k
  | add p q, n => p.eval n + q.eval n
  | mul p q, n => p.eval n * q.eval n

@[simp] theorem arg_eval (n : ℕ) : arg.eval n = n := rfl
@[simp] theorem fix_eval (n k : ℕ) : (fix k).eval n = k := rfl
@[simp] theorem one_eval (n : ℕ) : (1 : Bound).eval n = 1 := rfl
@[simp] theorem val_eval (n k : ℕ) : (OfNat.ofNat k : Bound).eval n = k := rfl
@[simp] theorem add_eval (p q : Bound) (n : ℕ) : (p+q).eval n = p.eval n + q.eval n := rfl
@[simp] theorem mul_eval (p q : Bound) (n : ℕ) : (p*q).eval n = p.eval n * q.eval n := rfl

def subst : Bound → Bound → Bound
  | arg, q => q
  | fix k, _ => fix k
  | add a b, q => add (a.subst q) (b.subst q)
  | mul a b, q => mul (a.subst q) (b.subst q)

@[simp] theorem eval_subst (p q : Bound) (n : ℕ) :
    (p.subst q).eval n = p.eval (q.eval n) := by
  induction p <;> simp_all [subst,eval]

theorem mono (p : Bound) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  induction p with
  | arg => exact h
  | fix _ => exact le_rfl
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b

end Bound

def Limited (f : A → ℕ) := ∃ p : Bound, ∀ a, f a ≤ p.eval (wt a)

end SafeFind
