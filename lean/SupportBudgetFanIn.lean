import SupportBudgetSensitivity

/-! The ordinary fan-in bound, including extra paid gates outside the output cone. -/

namespace CompactFusion.Budget.Net

open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} (C : Net n)

def port (s : Bool) (i : C.I) : C.I :=
  match C.G.node i with
  | .source => i
  | .meet a b | .join a b => if s then a else b

inductive Below (g : C.I) : C.I → Prop
  | top : Below g g
  | input (s : Bool) {i : C.I} : Below g i → C.G.node i ≠ .source → Below g (C.port s i)

variable (g : C.I)

def cone := univ.filter (C.Below g)
def paid := (C.cone g).filter (fun i => C.G.node i ≠ .source)
def terminals := C.cone g \ C.paid g

theorem paid_size : (C.paid g).card ≤ C.size := by
  rw [paid,card_filter,size,ands,ors,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (C.cone g)))
  refine sum_le_sum ?_
  intro i _
  cases C.G.node i <;> simp [charge]

theorem terminal_bound : (C.terminals g).card ≤ (C.paid g).card + 1 := by
  let L := (C.paid g).image (C.port true)
  let R := (C.paid g).image (C.port false)
  have sub : C.cone g ⊆ insert g (L ∪ R) := by
    intro i hi
    cases (mem_filter.mp hi).2 with
    | top => exact mem_insert_self _ _
    | @input s j h p =>
      have jpaid : j ∈ C.paid g := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,p⟩
      apply mem_insert_of_mem
      cases s
      · exact mem_union_right _ (mem_image.mpr ⟨j,jpaid,rfl⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨j,jpaid,rfl⟩)
  have lc : L.card ≤ (C.paid g).card := card_image_le
  have rc : R.card ≤ (C.paid g).card := card_image_le
  have c := (card_le_card sub).trans (card_insert_le _ _)
  have u := card_union_le L R
  have p : C.paid g ⊆ C.cone g := filter_subset _ _
  have q := card_sdiff_add_card_eq_card p
  unfold terminals
  omega

theorem origins :
    C.inputs g ⊆ (C.terminals g).biUnion C.inputs := by
  suffices step : ∀ i, C.Below g i → C.inputs i ⊆ (C.terminals g).biUnion C.inputs from
    step _ .top
  refine C.descend ?_
  intro i ih below
  cases op : C.G.node i with
  | source =>
    have f : i ∈ C.terminals g := by simp [terminals,cone,paid,below,op]
    exact fun _ t => mem_biUnion.mpr ⟨i,f,t⟩
  | meet a b =>
    have hot : C.G.node i ≠ .source := by simp [op]
    have l : C.Below g a := by simpa [port,op] using Below.input true below hot
    have r : C.Below g b := by simpa [port,op] using Below.input false below hot
    obtain ⟨da,db,_⟩ := C.G.andGate op
    exact (C.inputs_meet op).trans (union_subset (ih a da l) (ih b db r))
  | join a b =>
    have hot : C.G.node i ≠ .source := by simp [op]
    have l : C.Below g a := by simpa [port,op] using Below.input true below hot
    have r : C.Below g b := by simpa [port,op] using Below.input false below hot
    obtain ⟨da,db,_⟩ := C.G.orGate op
    exact (C.inputs_join op).trans (union_subset (ih a da l) (ih b db r))

theorem inputs_size : (C.inputs g).card ≤ C.size + 1 := by
  have count := (card_le_card (C.origins g)).trans card_biUnion_le
  have cap : (∑ i ∈ C.terminals g, (C.inputs i).card) ≤ (C.terminals g).card := by
    have one : ∀ i ∈ C.terminals g, (C.inputs i).card ≤ 1 := by
      intro i hi
      obtain ⟨t,r⟩ := mem_sdiff.mp hi
      apply C.at_input
      exact of_not_not (fun h => r (mem_filter.mpr ⟨t,h⟩))
    simpa using sum_le_card_nsmul (C.terminals g) (fun i => (C.inputs i).card) 1 one
  exact count.trans (cap.trans ((C.terminal_bound g).trans (Nat.add_le_add_right
    (C.paid_size g) _)))

#print axioms inputs_size

end
end CompactFusion.Budget.Net
