import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Two counts and the local rigidity steps for the signed-literal lists.
The existence of the missing projection follows separately from the incidences,
copy lengths and the number of unread inputs. -/
namespace ReadingOtherCopies
open Finset
variable {V : Type} [DecidableEq V]
abbrev Word (V : Type) := V → Bool

def seen (D : Finset V) (w : Word V) : (↥D → Bool) := fun i => w i

def fixed (A : Finset V) (T : Finset (Word V)) :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ i ∉ A, x i = y i

/-- Every large enough remaining set of free coordinates has t coordinates
whose patterns cannot all occur in this slice. -/
def missing (S : Finset (Word V)) (t b : ℕ) : Prop := by
  classical
  exact ∀ T ⊆ S, T.Nonempty → ∀ B : Finset V, b < #B → fixed B T →
      ∃ D ⊆ B, #D = t ∧ #(T.image (seen D)) < 2^t

theorem loss {t b : ℕ} {S : Finset (Word V)} (bad : missing S t b)
    (nz : 0 < t) (h : ℕ) (T : Finset (Word V)) (sub : T ⊆ S) (B : Finset V) (fr : fixed B T)
    (size : b + t*h ≤ #B) :
    #T ≤ (2^t - 1)^h * 2^(#B-t*h) := by
  classical
  induction h generalizing T B with
  | zero =>
    have inj : Set.InjOn (seen B) ↑T := by
      intro x hx y hy eq
      funext i
      by_cases g : i ∈ B
      · exact congrFun eq ⟨i,g⟩
      · exact fr x hx y hy i g
    have count := (card_image_iff.mpr inj).symm.le.trans (card_le_univ _)
    simpa [Fintype.card_fun] using count
  | succ h ih =>
    by_cases e : T.Nonempty
    · rw [Nat.mul_succ] at size ⊢
      obtain ⟨D,d,dt,lt⟩ := bad T sub e B (by omega) fr
      have cs := card_sdiff d
      let U := T.image (seen D)
      let cell := fun v => T.filter (fun w => seen D w = v)
      have tot : #T = ∑ v ∈ U, #(cell v) :=
        card_eq_sum_card_fiberwise (f:=seen D) (fun w hw => mem_image_of_mem _ hw)
      let bound := (2^t-1)^h * 2^(#B-(t*h+t))
      have one : ∀ v ∈ U, #(cell v) ≤ bound := by
        intro v _
        have ss : cell v ⊆ T := filter_subset _ _
        have ff : fixed (B \ D) (cell v) := by
          intro x hx y hy i g
          by_cases hi : i ∈ D
          · have same := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
            exact congrFun same ⟨i,hi⟩
          · exact fr x (ss hx) y (ss hy) i (fun hB => g (mem_sdiff.mpr ⟨hB,hi⟩))
        have e' : #(B \ D) - t*h = #B-(t*h+t) := by omega
        have use := ih _ (ss.trans sub) _ ff (by omega)
        rw [e'] at use
        exact use
      rw [tot]
      apply le_trans (sum_le_card_nsmul _ _ _ one)
      change #U * bound ≤ _
      rw [pow_succ', Nat.mul_assoc]
      exact Nat.mul_le_mul_right bound (Nat.le_sub_one_of_lt lt)
    · rw [not_nonempty_iff_eq_empty.mp e, card_empty]
      exact Nat.zero_le _

theorem price [Fintype V] {t b : ℕ} (nz : 0 < t) (h : ℕ)
    (A : Finset (Finset (Word V))) (cover : ∀ w, ∃ T ∈ A, w ∈ T)
    (fail : ∀ T ∈ A, missing T t b) (gap : b+t*h ≤ Fintype.card V) :
    (2^t)^h ≤ #A * (2^t-1)^h := by
  classical
  let bound := (2^t-1)^h * 2^(Fintype.card V-t*h)
  have boundOne : ∀ T ∈ A, #T ≤ bound := by
    intro T hT
    have fx : fixed univ T := fun _ _ _ _ i no => False.elim (no (mem_univ i))
    simpa only [card_univ] using loss (fail T hT) nz h T (Subset.refl _) univ fx
      (by simpa only [card_univ] using gap)
  have allWords : (univ : Finset (Word V)) ⊆ A.biUnion id :=
    fun x _ => mem_biUnion.mpr (cover x)
  have hi := (card_le_card allWords).trans
    (card_biUnion_le.trans (sum_le_card_nsmul A _ bound boundOne))
  change #(univ : Finset (Word V)) ≤ #A * bound at hi
  simp only [Word, card_univ, Fintype.card_fun, Fintype.card_bool] at hi
  apply Nat.le_of_mul_le_mul_right (c:=2^(Fintype.card V-t*h)) _ (Nat.pow_pos (by decide))
  rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (by omega), Nat.mul_assoc]
  exact hi

def vote (a b c : Bool) := (a && b) || (b && c) || (a && c)

/-- At a gate with its input and output classes matched, provided no
root reads either of the other roots, slice down to three unary tables. -/
theorem signs (u v w : Bool → Bool) (s : Bool)
    (same : ∀ a b c, vote (u a) (v b) (w c) = (vote a b c ^^ s)) :
    ∀ d, u d = (d ^^ s) ∧ v d = (d ^^ s) ∧ w d = (d ^^ s) := by
  have small : ∀ a b c d e f s : Bool,
      (∀ i j k : Bool, vote (if i then b else a) (if j then d else c)
         (if k then f else e) = (vote i j k ^^ s)) →
      ∀ t : Bool, (if t then b else a) = (t ^^ s) ∧
         (if t then d else c) = (t ^^ s) ∧ (if t then f else e) = (t ^^ s) := by decide
  have z := small (u false) (u true) (v false) (v true) (w false) (w true) s
  have pred : ∀ i j k : Bool, vote (if i then u true else u false)
      (if j then v true else v false) (if k then w true else w false) =
      (vote i j k ^^ s) := by
    intro i j k
    cases i <;> cases j <;> cases k <;> exact same _ _ _
  intro t
  cases t
  · exact z pred false
  · exact z pred true

/-- Dependence on both clean bits pins down the original majority class.
Afterwards there is no choice of the remaining root or the gate sign. -/
theorem extension :
    ∀ x y s r : Bool,
      (∀ a b : Bool, vote y (a ^^ s) (b ^^ s) = (vote x a b ^^ r)) →
      y = (x ^^ s) ∧ r = s := by decide

theorem both :
    ∀ x s : Bool,
      (∃ a : Bool, vote x (a ^^ s) s ≠ vote x (a ^^ s) (!s)) ∧
      (∃ b : Bool, vote x s (b ^^ s) ≠ vote x (!s) (b ^^ s)) := by decide

#print axioms signs
#print axioms extension
#print axioms both
#print axioms loss
#print axioms price
end ReadingOtherCopies
