import PhysicalPnp.ClauseFrontierMerge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite subcubes and exact counts of a continuation bit that changes when
any free coordinate is flipped. All cardinalities count ordinary bit strings. -/
namespace PhysicalPnp.ClauseFrontier

open Std.Sat
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def off (p : Finset α) (x base : α → Bool) : Prop := ∀ i ∉ p, x i = base i

instance (p : Finset α) (x base : α → Bool) : Decidable (off p x base) :=
  inferInstanceAs (Decidable (∀ i, i ∉ p → x i = base i))

def fill (p : Finset α) (base : α → Bool) (u : p → Bool) (i : α) : Bool :=
  if h : i ∈ p then u ⟨i,h⟩ else base i

omit [Fintype α] in
theorem fill_off (p : Finset α) (base : α → Bool) (u : p → Bool) : off p (fill p base u) base := by
  intro i hi
  simp [fill,hi]

def cube (p : Finset α) (base : α → Bool) : Finset (α → Bool) :=
  Finset.univ.filter fun x => off p x base

@[simp] theorem mem_cube (p : Finset α) (base x : α → Bool) :
    x ∈ cube p base ↔ off p x base := by simp [cube]

theorem cube_card (p : Finset α) (base : α → Bool) : (cube p base).card = 2^p.card := by
  have same : cube p base = Finset.univ.image (fill p base) := by
    ext x
    simp only [mem_cube,Finset.mem_image,Finset.mem_univ,true_and]
    refine ⟨fun h => ⟨fun i => x i,?_⟩,fun ⟨u,eq⟩ => eq ▸ fill_off p base u⟩
    funext i
    by_cases hi : i ∈ p <;> simp [fill,hi]
    exact (h i hi).symm
  have inj : Function.Injective (fill p base) := by
    intro u v eq
    funext i
    simpa [fill,i.property] using congrFun eq i.val
  rw [same,Finset.card_image_of_injective _ inj]
  simp

def selected (p : Finset α) (base : α → Bool) (test : (α → Bool) → Bool) :=
  (cube p base).filter fun x => test x = true

@[simp] theorem mem_selected (p : Finset α) (base x : α → Bool) (test : (α → Bool) → Bool) :
    x ∈ selected p base test ↔ off p x base ∧ test x = true := by simp [selected]

def flip (i : α) (x : α → Bool) : α → Bool := Function.update x i (!x i)

omit [Fintype α] in
theorem flip_twice (i : α) (x : α → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases eq : j = i <;> simp [flip,eq]

omit [Fintype α] in
theorem flip_off (p : Finset α) (x base : α → Bool) (i : α) (hi : i ∈ p) (h : off p x base) :
    off p (flip i x) base := by
  intro j hj
  have ne : j ≠ i := fun eq => hj (eq ▸ hi)
  simpa [flip,ne] using h j hj

theorem balanced (p : Finset α) (base : α → Bool) (test : (α → Bool) → Bool)
    (i : α) (hi : i ∈ p) (toggle : ∀ x, test (flip i x) = !test x) :
    2 * (selected p base test).card = 2^p.card := by
  let yes := selected p base test
  let no := selected p base (fun x => !test x)
  have eq : yes.image (flip i) = no := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨o,h⟩ := (mem_selected ..).mp hy
      exact (mem_selected ..).mpr ⟨flip_off _ _ _ _ hi o,by simp [toggle,h]⟩
    · intro hx
      obtain ⟨o,h⟩ := (mem_selected ..).mp hx
      exact ⟨flip i x,(mem_selected ..).mpr ⟨flip_off _ _ _ _ hi o,by simpa [toggle] using h⟩,flip_twice i x⟩
  have n : no.card = yes.card := by
    rw [←eq,Finset.card_image_of_injective _ (fun x y h => by simpa [flip_twice] using congrArg (flip i) h)]
  have partition : yes.card + no.card = (cube p base).card := by
    simpa [yes,no,selected] using
      (Finset.filter_card_add_filter_neg_card_eq_card (s := cube p base) (fun x => test x = true))
  rw [n,cube_card] at partition
  exact (two_mul _).trans partition

end PhysicalPnp.ClauseFrontier
