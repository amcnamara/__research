import PhysicalPnp.TourSwitchOddRingSecond

/-! A cyclic order beginning at the layer containing the pinned raw vertex
attains the lower bound. The initial layer costs at most s−1 live colors.
All other vertices occur in two consecutive groups of scope at most 2s. -/
namespace PhysicalPnp.TourSwitchOddRing

open Equiv Equiv.Perm
open TourSwitchParse (Board Directory Represents)
open TourSwitchFrontier (Region rootGroup groups width)

variable {B : Board (n+1)} (D : Directory B) (e : Fin (n+1) ≃ Vertex m)
  (p : Base m) (spec : Represents B (matrix e p))

private def shift (e : Fin (n+1) ≃ Vertex m) : Lane m ≃ Lane m where
  toFun j := j+(e 0).1
  invFun k := k-(e 0).1
  left_inv j := by simp
  right_inv k := by simp

private theorem shift_step (j : Lane m) : shift e (rot m j)=rot m (shift e j) := by
  change rot m j+(e 0).1=rot m (j+(e 0).1)
  rw [finRotate_succ_apply,finRotate_succ_apply]
  abel

/-- The first root belongs to the same geometric layer as numerical vertex zero. -/
def cyclicOrder (D : Directory B) (e : Fin (n+1) ≃ Vertex m) : List (Fin (n+1)) :=
  List.ofFn (fun j : Lane m => D.root (e.symm (shift e j,0)))

include spec in
theorem cyclic_perm : (cyclicOrder D e).Perm D.roots := by
  let f := (shift e).trans (rootNames D e p spec).symm
  have value (j : Lane m) : (f j).val=D.root (e.symm (shift e j,0)) := rfl
  have nd : (cyclicOrder D e).Nodup := List.nodup_ofFn_ofInjective
    (fun a b eq => f.injective (Subtype.ext ((value a).trans (eq.trans (value b).symm))))
  apply (List.perm_ext_iff_of_nodup nd D.roots_nodup).mpr
  intro r
  rw [cyclicOrder,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact List.mem_toFinset.mp (f j).property
  · intro inside
    let v : D.Root := ⟨r,List.mem_toFinset.mpr inside⟩
    obtain ⟨j,eq⟩ := f.surjective v
    exact ⟨j,(value j).symm.trans (congrArg Subtype.val eq)⟩

private theorem survivors (s : Finset (Fin (n+1))) : (unpinned s).card≤(s.erase 0).card := by
  apply Finset.card_le_card_of_injOn Fin.succ (fun i hi => Finset.mem_erase.mpr
    ⟨Fin.succ_ne_zero i,(Finset.mem_filter.mp hi).2⟩)
  exact fun _ _ _ _ h => Fin.succ_injective _ h

private def exception (e : Fin (n+1) ≃ Vertex m) := unpinned (strip e (e 0).1)

private theorem exceptional : (exception e).card≤side m-1 := by
  have cap := survivors (strip e (e 0).1)
  rwa [Finset.card_erase_of_mem ((mem_strip e 0 _).mpr rfl),strip_card] at cap

include spec in
theorem scope_upper (r : Fin (n+1)) (hr : r∈D.roots) : (rootGroup D r).scope.card≤2*side m := by
  rw [scope_shape D e p spec _ hr]
  let a := strip e (e r).1
  let b := strip e (rot m (e r).1)
  have count := (survivors (a∪b)).trans ((Finset.card_le_card (Finset.erase_subset 0 (a∪b))).trans
    (Finset.card_union_le a b))
  simpa only [a,b,strip_card,two_mul] using count

private def position (e : Fin (n+1) ≃ Vertex m) (u : Fin n) : Lane m :=
  (shift e).symm (e u.succ).1

private theorem away_zero (i : Fin n) (outside : i∉exception e) : position e i≠0 := by
  intro zero
  apply outside
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,(mem_strip e i.succ _).mpr ?_⟩
  calc (e i.succ).1=shift e (position e i) := ((shift e).apply_symm_apply _).symm
       _=shift e 0 := congrArg (shift e) zero
       _=_ := by simp [shift]

include spec in
theorem cyclic_width : width (groups D (cyclicOrder D e))=3*side m-1 := by
  apply Nat.le_antisymm _ (second_cut D e p spec _ (cyclic_perm D e p spec))
  rw [groups,cyclicOrder,List.map_ofFn]
  let start (u : Fin n) : ℤ := ((position e u).val : ℤ)-1
  apply (TourSwitchFrontier.width_of_windows _ (exception e) start (2*side m) ?_).trans
  · have cap := exceptional e
    unfold side at *
    omega
  · intro j
    let r := D.root (e.symm (shift e j,0))
    have hr : r∈D.roots := (D.mem_roots r).mpr (D.root_root _)
    have layer : (e r).1=shift e j := (root_layer D e p spec _).trans (by simp)
    refine ⟨scope_upper D e p spec r hr,?_⟩
    intro u present outside
    have here := (scope_iff D e p spec r hr u).mp present
    rw [layer] at here
    rcases here with source|target
    · have time : position e u=j := (shift e).symm_apply_eq.mpr source
      dsimp only [start]
      rw [time]
      omega
    · have time : position e u=rot m j := (shift e).symm_apply_eq.mpr (target.trans (shift_step e j).symm)
      have last : j≠Fin.last (2*m+2) := by
        rintro rfl
        exact away_zero e u outside (time.trans finRotate_last)
      have v := coe_finRotate_of_ne_last last
      dsimp only [start]
      rw [time,v]
      omega

/-- This minimum is over the real raw interface, including the default
order, every certified order, and any hints the parser discards. -/
theorem best_raw (m : ℕ) (yes : Bool) :
    IsLeast (Set.range (fun hint => TourSwitchFrontier.widthAt hint (size m) (word m yes))) (3*side m-1) := by
  obtain ⟨B,hit⟩ := parsed m yes
  let e := number m
  let p := base m yes
  have h := parsed_spec m yes B hit
  let os := cyclicOrder B.directory e
  have ord := cyclic_perm B.directory e p h
  have dim : TourSwitchWord.side (word m yes).length=size m := by
    rw [word,TourSwitchWord.encode_length,TourSwitchWord.side_square]
  refine ⟨⟨some (os.map Fin.val),?_⟩,?_⟩
  · have actual := TourSwitchFrontier.widthAt_chosen (word m yes) hit os ord
    rw [dim] at actual
    exact actual.trans (cyclic_width B.directory e p h)
  · rintro _ ⟨hint,rfl⟩
    exact raw_second m yes hint

end PhysicalPnp.TourSwitchOddRing
