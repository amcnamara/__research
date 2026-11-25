import PhysicalPnp.RingTapeColumnsLayoutOrder
import PhysicalPnp.RingTapeColumnsOriginals

/-! Connect the unary column writer's precise byte layout to the ordinary
single-tape ring compiler, without supplying an ordered station itinerary. -/
namespace PhysicalPnp.RingTapeColumns
open WiringTripleRouting
open SharingCircle (Triple)

private theorem original_positions (F : List (Triple ℕ)) (j : ℕ) :
    originalsAt j F=(List.finRange F.length).flatMap (fun i=>rendering originalFields 0 (j+3*i.val) 0) := by
  induction F generalizing j with
  | nil=>rfl
  | cons r rs ih=>
    simp only [originalsAt,List.length_cons,List.finRange_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      Fin.val_zero,Nat.mul_zero,Nat.add_zero,Fin.val_succ,ih,Nat.mul_add,Nat.mul_one]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem originals_layout (F : List (Triple ℕ)) :
    originalsAt 0 F=((List.finRange F.length).flatMap originals).flatMap (three F) := by
  rw [original_positions,List.flatMap_assoc]
  simp only [Nat.zero_add,original_group]

theorem layout (F : List (Triple ℕ)) :
    let xs:=F.flatMap Triple.sites
    linksAt xs 0 xs++originalsAt 0 F=RingTapeSchedule.input (rail F) (copy F) (order F) := by
  dsimp only
  have links_:=links_layout F
  dsimp only at links_
  rw [links_,originals_layout,←List.flatMap_append]
  exact as_input F

end PhysicalPnp.RingTapeColumns
