import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Count accepted ternary words together with coordinates sensitive to a
one-symbol change. A rejected word certified by at most two coordinates can
account for at most four such pairs, two alternative symbols per coordinate. -/
namespace PhysicalPnp.GroundReadoutGateBoundaryCount

abbrev Word (b : ℕ) := Fin b→Fin 3

def ApartOnly (x y : Word b) (i : Fin b) := x i≠y i ∧ ∀j,j≠i → x j=y j

instance (x y : Word b) (i : Fin b) : Decidable (ApartOnly x y i) := by
  unfold ApartOnly
  infer_instance

def rejected (S : Word b→Bool) := Finset.univ.filter (fun y=>S y=false)

def frontier (S : Word b→Bool) : Finset (Word b × Fin b) :=
  Finset.univ.filter (fun p=>S p.1=true ∧ ∃ y,S y=false ∧ ApartOnly p.1 y p.2)

private def variants (y : Word b) (i : Fin b) : Finset (Word b × Fin b) :=
  (Finset.univ.erase (y i)).image (fun v=>(Function.update y i v,i))

private theorem variants_le (y : Word b) (i : Fin b) : (variants y i).card≤2 := by
  calc
    (variants y i).card ≤ (Finset.univ.erase (y i)).card := Finset.card_image_le
    _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl

private theorem mem_variants (x y : Word b) (i : Fin b) (apart : ApartOnly x y i) :
    (x,i)∈variants y i := by
  have same : Function.update y i (x i)=x := by
    funext j
    by_cases h : j=i
    · subst j
      exact Function.update_self ..
    · exact (Function.update_of_ne h _ _).trans (apart.2 j h).symm
  exact Finset.mem_image.mpr ⟨x i,Finset.mem_erase.mpr ⟨apart.1,Finset.mem_univ _⟩,
    congrArg (fun w : Word b=>(w,i)) same⟩

/-- Each rejected legal word carries a set of at most two positions on which
all accepted words differ from it in at least one place. -/
theorem frontier_le (S : Word b→Bool)
    (cert : ∀y,S y=false → ∃I : Finset (Fin b), I.card≤2 ∧ ∀x,S x=true → ∃i∈I,x i≠y i) :
    (frontier S).card≤4*(rejected S).card := by
  classical
  have all (y : Word b) : ∃I : Finset (Fin b), I.card≤2 ∧
      (S y=false → ∀x,S x=true → ∃i∈I,x i≠y i) := by
    by_cases h : S y=false
    · obtain ⟨I,small,hit⟩ := cert y h
      exact ⟨I,small,fun _=>hit⟩
    · exact ⟨∅,by simp,fun bad=>(h bad).elim⟩
  choose indices small hit using all
  let repairs (y : Word b) := (indices y).biUnion (variants y)
  have four (y : Word b) : (repairs y).card≤4 :=
    (Finset.card_biUnion_le_card_mul _ _ 2 (fun i _=>variants_le y i)).trans (Nat.mul_le_mul_right 2 (small y))
  have covered : frontier S ⊆ (rejected S).biUnion repairs := by
    rintro ⟨x,i⟩ mem
    obtain ⟨accept,y,invalid,apart⟩ := (Finset.mem_filter.mp mem).2
    obtain ⟨j,index,neq⟩ := hit y invalid x accept
    have eq : j=i := by
      by_contra other
      exact neq (apart.2 j other)
    subst j
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,invalid⟩,
      Finset.mem_biUnion.mpr ⟨i,index,mem_variants x y i apart⟩⟩
  exact (Finset.card_le_card covered).trans ((Finset.card_biUnion_le_card_mul _ _ 4
    (fun y _=>four y)).trans_eq (Nat.mul_comm _ _))

theorem empty_word (S : Word 0→Bool) : frontier S=∅ := by simp [frontier]

end PhysicalPnp.GroundReadoutGateBoundaryCount
