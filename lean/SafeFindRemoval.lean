import SafeFindCore
import DeletingOneMeasuredPair

/-! A simultaneous peel round supplies the first removed vertex of any
shattered set, even with ties. -/
namespace SafeFind
open Finset

variable {n d k : ℕ} {g : Graph} {a : Sites}

def neighbours (n : ℕ) (g : Graph) (a : Sites) (i : Fin n) :=
  univ.filter fun j : Fin n => j.val ∈ near g a i.val

theorem neighbours_card (i : Fin n) :
    (neighbours n g a i).card ≤ (near g a i.val).length := by
  have sub : (neighbours n g a i).image Fin.val ⊆ (near g a i.val).toFinset := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact List.mem_toFinset.mpr (mem_filter.mp hj).2
  have h := (card_le_card sub).trans (List.toFinset_card_le _)
  rwa [card_image_of_injective _ Fin.val_injective] at h

def Clique (g : Graph) (s : Finset (Fin n)) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → linked g i j = true

theorem round_order (n : ℕ) (h : (peel d g)^[k] a = []) :
    ∃ later : Fin n → Finset (Fin n), (∀ i, (later i).card ≤ d) ∧
      ∀ s : Finset (Fin n), s.Nonempty → (∀ i ∈ s, i.val ∈ a) → Clique g s →
        ∃ i ∈ s, s.erase i ⊆ later i := by
  induction k generalizing a with
  | zero =>
    change a = [] at h
    refine ⟨fun _ => ∅,by simp,?_⟩
    rintro s ⟨i,hi⟩ keep _
    have := keep i hi
    simp [h] at this
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨L,width,first⟩ := ih h
    let last (i : Fin n) := if (near g a i.val).length ≤ d then neighbours n g a i else L i
    refine ⟨last,?_,?_⟩
    · intro i
      dsimp [last]
      split
      · exact neighbours_card i |>.trans (by assumption)
      · exact width i
    intro s non keep clique
    by_cases old : ∀ i ∈ s, d < (near g a i.val).length
    · obtain ⟨i,hi,le⟩ := first s non (fun j hj =>
        (peel_iff j.val).mpr ⟨keep j hj,old j hj⟩) clique
      exact ⟨i,hi,by simpa only [last,if_neg (Nat.not_le.mpr (old i hi))]⟩
    push_neg at old
    obtain ⟨i,hi,few⟩ := old
    refine ⟨i,hi,?_⟩
    dsimp [last]
    rw [if_pos few]
    intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨mem_univ _,List.mem_filter.mpr
      ⟨keep j mem,clique i hi j mem (Ne.symm ne)⟩⟩

theorem peeled_bound (A : Finset (Finset (Fin n))) (z : eligible n d g = [])
    (pairs : ∀ s, A.Shatters s → Clique g s) :
    A.card ≤ 1 + n * 2^d := by
  obtain ⟨L,width,first⟩ := round_order n (k:=n) (g:=g) (d:=d) (a:=List.range n)
    (core_empty z)
  simpa using DeletingOneMeasuredPair.terminal A L d width
    (fun s fs ne => first s ne (fun j _ => List.mem_range.mpr j.isLt) (pairs s fs))

end SafeFind
