import PhysicalPnp.IncidenceBagColorNeutralFix

/-! A normalized finite-state spin model on each compiled clause. Bond
violations cost one, as does disagreeing with the local routing preference.
Its zero-energy microstates are in bijection with the original SAT models. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Energy
open Std.Sat

def row (c : CNF.Clause (Fin n)) (a : Bits n) (h : Local c.length → Palette) : ℕ :=
  let color:=Sum.elim (commonColor a) h
  let bonds:=(rowLinks c).countP fun (i,j) => color i==color j
  let ties:=(List.finRange c.length).countP fun j => (h (.inr (j,0))==2) !=
    prefer (h (.inl j.castSucc)==1) (a (c.get j).1 == (c.get j).2)
  bonds+ties

theorem row_zero (c : CNF.Clause (Fin n)) (a : Bits n) (h : Local c.length → Palette) :
    row c a h=0 ↔ Preferred c a h := by
  simp [row,Preferred,Proper,List.countP_eq_zero,Prod.forall]

abbrev State (F : CNF (Fin n)) :=
  Bits n × ((j : Fin F.length) → Local (F.get j).length → Palette)

def value (F : CNF (Fin n)) (s : State F) := ∑ j : Fin F.length,row (F.get j) s.1 (s.2 j)

theorem zero_iff (F : CNF (Fin n)) (s : State F) :
    value F s=0 ↔ ∀j,Preferred (F.get j) s.1 (s.2 j) := by
  simp [value,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),row_zero]

private theorem each (F : CNF (Fin n)) (a : Bits n) :
    F.eval a=true ↔ ∀j : Fin F.length,(F.get j).eval a=true := by
  rw [CNF.eval,List.all_eq_true]
  constructor
  · exact fun good j => good _ (List.get_mem ..)
  · intro good c mem
    obtain ⟨j,rfl⟩:=List.mem_iff_get.mp mem
    exact good j

def realize (F : CNF (Fin n)) (a : Bits n) : State F :=
  (a,fun j=>extendRow (F.get j) a)

def models (F : CNF (Fin n)) := {a : Bits n // F.eval a=true}
def zeroStates (F : CNF (Fin n)) := {s : State F // value F s=0}

def correspondence (F : CNF (Fin n)) : zeroStates F ≃ models F where
  toFun s:=⟨s.val.1,(each ..).mpr (fun j=>
    (row_iff ..).mp ((row_named ..).mpr ⟨_,((zero_iff ..).mp s.property j).1⟩))⟩
  invFun a:=⟨realize F a.val,(zero_iff ..).mpr
    (fun j=>preferred_model _ _ ((each ..).mp a.property j))⟩
  left_inv s:=by
    apply Subtype.ext
    change realize F s.val.1=s.val
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact (preferred_unique _ _ _ ((zero_iff ..).mp s.property j)).symm
  right_inv _:=rfl

theorem same_count (F : CNF (Fin n)) : Fintype.card {s : State F // value F s=0} =
    Fintype.card {a : Bits n // F.eval a=true} := Fintype.card_congr (correspondence F)

theorem exists_iff (F : CNF (Fin n)) : (∃ s : State F,value F s=0) ↔ (compile F).Three := by
  rw [compile_iff]
  constructor
  · rintro ⟨s,z⟩
    exact ⟨_,((correspondence F) ⟨s,z⟩).property⟩
  · rintro ⟨a,sat⟩
    exact ⟨_,((correspondence F).symm ⟨a,sat⟩).property⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral.Energy
