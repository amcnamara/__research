import SharingTwoMinimalPermissionSets
import EqualityInTheSignedSectionBound

/-! Reduce a count of named bits on the original cube to the two
combinatorial inputs in the working argument, a placement on each
balanced set of coordinates and a bound on the size of a family of
small diameter. Neither combinatorial input is assumed for other maps. -/

open Finset LightSections
namespace PermissionSection
noncomputable section
variable {I A M N : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] {h d t : ℕ}

omit [Fintype I] in
def face (C X S : Finset I) (i : I) : K := if i ∈ C ∪ S ∩ X then 1 else 0

theorem degree_on_face {B X : Finset I} (C : Finset I) (sub : X ⊆ B)
    {f : (I → K) → K} (low : onAnswers (van Bᶜ) d f) :
    Low d (fun S => f (face C X S)) := by
  let x := face C X ∅
  obtain ⟨P, p, fit⟩ := low x
  have eq (S) : f (face C X S) = P (C ∪ S ∩ X) := by
    have dif : face C X S - x ∈ van Bᶜ := by
      intro i hi
      have no : i ∉ X := fun h => mem_compl.mp hi (sub h)
      simp [face, x, no]
    have id : ones (face C X S) = C ∪ S ∩ X := by
      ext i
      simp only [ones, mem_filter, mem_univ, true_and, face]
      split <;> simp_all
    simpa only [add_sub_cancel, id] using fit _ dif
  simp_rw [eq]
  exact on_face p C X

/-- C is the constant part, X is the permitted variable part of
the pivot set B, and each message requires its own minimal word. -/
def placement (A : Type) [Fintype A] [DecidableEq A] (h d : ℕ) (far : M → M → Prop) :=
  ∀ B : Finset (Clause A), #B = 8*h → (∀ y, #(B ∩ required y) = h) →
    ∃ C X : Finset (Clause A), X ⊆ B ∧ ∃ word : M → Finset (Clause A),
      (∀ m, #(word m) = h) ∧
      (∀ S, accepts (face C X S) ↔ ∃ m, word m ⊆ S) ∧
      (∀ a b, far a b → d < #(word b \ word a)) ∧
      (∀ a b c, far a b → word c ⊆ word a ∪ word b → c = a ∨ c = b)

theorem count_at_boundary [Fintype M] [Fintype N] (far : M → M → Prop)
    (hv : 136 ≤ Fintype.card A) (W : Space (Clause A)) (dw : dim W = 8*h) (td : t*d = h)
    (F : N → (Clause A → K) → K) (low : ∀ j, onAnswers W d (F j))
    (failure : ∀ x, accepts x → ∃ J : Fin t → N, (∀ i, F (J i) x = 1) ∧
      ∀ z, (∀ i, F (J i) z = 1) → accepts z)
    (plant : placement A h d far)
    (limit : ℕ) (diam : ∀ S : Finset M, (∀ a ∈ S, ∀ b ∈ S, ¬far a b) → #S ≤ limit) :
    Fintype.card M ≤ (Fintype.card N)^t * limit := by
  classical
  have fail (x) (a : accepts x) : ∃ L : List N, L.length ≤ t ∧
      ∀ z, L.map (fun j => F j z) = L.map (fun j => F j x) → accepts z := by
    obtain ⟨J, all, ok⟩ := failure x a
    refine ⟨List.ofFn J, by simp, ?_⟩
    intro z eq
    rw [List.map_ofFn, List.map_ofFn] at eq
    exact ok z fun i => (congrFun (List.ofFn_injective eq) i).trans (all i)
  obtain ⟨B, rfl, size, balanced⟩ := forced_coordinates hv W dw td F low fail
  obtain ⟨C,X,sub,word,length,sat,dist,sep⟩ := plant B size balanced
  let worksAt (J : Fin t → N) (x) := ∀ i, F (J i) x = 1
  let good (J : Fin t → N) := ∀ z, worksAt J z → accepts z
  let covers (J : Fin t → N) := univ.filter fun m => good J ∧ worksAt J (face C X (word m))
  have all : (univ : Finset M) ⊆ univ.biUnion covers := by
    intro m _
    obtain ⟨J, ok, sound⟩ := failure _ ((sat (word m)).mpr ⟨m, Subset.refl _⟩)
    exact mem_biUnion.mpr ⟨J,mem_univ _,mem_filter.mpr ⟨mem_univ _,sound,ok⟩⟩
  have small (J : Fin t → N) (_ : J ∈ univ) : #(covers J) ≤ limit := by
    apply diam
    intro a ha b hb hab
    obtain ⟨_, sound, va⟩ := mem_filter.mp ha
    obtain ⟨_, _, vb⟩ := mem_filter.mp hb
    let G j S := F j (face C X S)
    have coord j := degree_on_face C sub (low j)
    refine cannot_share G (List.ofFn J) coord (by rw [List.length_ofFn,td])
      (word a) (word b) (length a) (length b) (dist a b hab) ?_ ?_ ?_
    · intro j hj
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
      exact va i
    · intro j hj
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
      exact vb i
    intro S inside pos
    obtain ⟨c, sc⟩ := (sat S).mp (sound _ (fun i => pos _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    rcases sep a b c hab (sc.trans inside) with rfl | rfl
    · exact .inl sc
    · exact .inr sc
  have result := (card_le_card all).trans (card_biUnion_le_card_mul univ covers limit small)
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using result

#print axioms count_at_boundary

end
end PermissionSection
