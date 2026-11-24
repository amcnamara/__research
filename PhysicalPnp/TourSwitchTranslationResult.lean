import PhysicalPnp.TourSwitchTranslationRawWork
import PhysicalPnp.TourSwitchTranslationMatched

/-! Matched ordinary adjacency files through the complete public program.
The same program and indexed polynomial apply on both outcomes. -/
namespace PhysicalPnp.TourSwitchTranslation

theorem read_yes_iff (cs : Fin (b+1)→Layer s) (good : ∀i,linked (cs i)=true) :
    (∃ out, read (word cs)=some (some out)) ↔ Tour cs := by
  constructor
  · rintro ⟨out,hit⟩
    obtain ⟨p,_,cov,tour⟩ := (show RawWitness _ _ from read_sound _ _ hit)
    exact (word_tour cs).1 ⟨p,cov,tour⟩
  · intro tour
    obtain ⟨result,hit⟩ := Option.isSome_iff_exists.mp (read_complete cs good)
    cases result with
    | none => exact False.elim ((read_no_iff cs good).1 hit tour)
    | some out => exact ⟨out,hit⟩

theorem matched_no (m : ℕ) : (rawReport (word (matched m false))).value=some none := by
  rw [rawReport_value,read_no_iff _ (matched_linked m false),matched_tour]
  decide

theorem matched_yes (m : ℕ) : ∃ out, (rawReport (word (matched m true))).value=some (some out) ∧
    TourSwitchRawBranch.verify (word (matched m true)) out=true := by
  let cs:=matched m true
  obtain ⟨out,hit⟩ := (read_yes_iff cs (matched_linked m true)).2 ((matched_tour m true).2 rfl)
  refine ⟨out,(rawReport_value _).trans hit,?_⟩
  apply (TourSwitchRawBranch.verify_iff (word cs) out).2
  have cert : RawWitness (word cs) out := read_sound _ _ hit
  have side : TourSwitchWord.side (word cs).length=size (index m) (index m) := by simp [word]
  refine ⟨by rw [side]; exact TourSwitchWord.encode_length _,?_,cert⟩
  rw [side]
  change TourSwitchParse.Regular (TourSwitchParse.matrix _ (TourSwitchWord.encode _))
  rw [TourSwitchWord.matrix_encode]
  exact matched_regular m true

theorem matched_work (m : ℕ) (yes : Bool) :
    (rawReport (word (matched m yes))).work ≤ rawBudget ((2*m+3)^4) ((2*m+3)^2) := by
  have work := rawReport_work (word (matched m yes))
  rw [show TourSwitchWord.side (word (matched m yes)).length = (2*m+3)^2 by
    simp [word,size,index,pow_two,Nat.add_assoc],matched_length] at work
  exact work

end PhysicalPnp.TourSwitchTranslation
