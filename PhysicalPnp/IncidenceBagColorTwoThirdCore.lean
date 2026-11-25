import PhysicalPnp.IncidenceBagColorTwoThird

/-! Deletion tests isolate an inclusion-minimal non-two-colorable demand. -/
namespace PhysicalPnp.IncidenceBag.Color.Third

open ClauseLocalAffineWork (Meter)

/-- Each test builds a demand vector, removes one vertex, and reuses the Gaussian reader. -/
def trim (E : Edges n) : List (Fin n) → Sites n → Meter (Sites n)
  | [],D => ⟨D,1⟩
  | i::is,D =>
    let small:=D.erase i
    let test:=Two.report E (mask small)
    let go:=trim E is (if test.value.isSome then D else small)
    ⟨go.value,go.work+test.work+8*(n+1)^2⟩

def core (E : Edges n) (D : Sites n) := trim E (List.finRange n) D

theorem trim_spec (E : Edges n) (is : List (Fin n)) (D : Sites n) (bad : ¬Possible E D) :
    let C:=(trim E is D).value
    C⊆D ∧ ¬Possible E C ∧ ∀i∈is,i∈C→Possible E (C.erase i) := by
  induction is generalizing D with
  | nil=>exact ⟨Finset.Subset.rfl,bad,by simp⟩
  | cons i is ih=>
    dsimp only [trim]
    split
    next yes=>
      obtain ⟨sub,no,others⟩:=ih D bad
      refine ⟨sub,no,fun j hj inC=>?_⟩
      rcases List.mem_cons.mp hj with rfl|next_
      · exact possible_subset ((possible_iff ..).mpr yes) (Finset.erase_subset_erase _ sub)
      · exact others _ next_ inC
    next no=>
      have bad' : ¬Possible E (D.erase i) := fun g=>no ((possible_iff ..).mp g)
      obtain ⟨sub,rem,others⟩:=ih _ bad'
      refine ⟨sub.trans (Finset.erase_subset ..),rem,fun j hj inC=>?_⟩
      rcases List.mem_cons.mp hj with rfl|next_
      · exact ((Finset.mem_erase.mp (sub inC)).1 rfl).elim
      · exact others _ next_ inC

theorem core_spec (E : Edges n) (D : Sites n) (bad : ¬Possible E D) :
    let C:=(core E D).value
    C⊆D ∧ ¬Possible E C ∧ ∀i∈C,Possible E (C.erase i) := by
  obtain ⟨sub,no,yes⟩:=trim_spec E (List.finRange n) D bad
  exact ⟨sub,no,fun i hi=>yes i (List.mem_finRange i) hi⟩

theorem core_work (E : Edges n) (D : Sites n) :
    (core E D).work≤1+n*(Two.budget n E.length+8*(n+1)^2) := by
  suffices ∀is : List (Fin n),∀D : Sites n,(trim E is D).work≤
      1+is.length*(Two.budget n E.length+8*(n+1)^2) by simpa [core] using this (List.finRange n) D
  intro is
  induction is with
  | nil=>simp [trim]
  | cons i is ih=>
    intro D
    have test:=Two.work E (mask (D.erase i))
    simp only [trim,List.length_cons]
    rw [Nat.succ_mul is.length (Two.budget n E.length+8*(n+1)^2)]
    have rec:=ih (if (Two.report E (mask (D.erase i))).value.isSome then D else D.erase i)
    omega

end PhysicalPnp.IncidenceBag.Color.Third
