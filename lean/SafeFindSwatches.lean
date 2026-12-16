import SafeFindSections

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

theorem strip4 {s : Spec} {xs : Lineup} {u : Levels} :
    List.Forall₂ Fits (s::xs) u ↔
      ∃ b t, Fits s b ∧ List.Forall₂ Fits xs t ∧ u=b::t :=
  List.forall₂_cons_left_iff

theorem sample_a {s e : Bool} {v : Levels} (h : Palette (trackA s e) v) :
    ∃ x, v=qA s e x := by
  simp [Palette,trackA,hold,ProgrammedMatchingStrip.emit,resetter,pads,
    rule,O,empty,strip4,List.forall₂_nil_left_iff,Fits,List.replicate_succ] at h
  obtain ⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,⟨x,_,⟨y,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  exact ⟨(x,y),rfl⟩

theorem sample_b {s : Bool} {v : Levels} (h : Palette (trackB s) v) :
    ∃ x, v=qB x := by
  simp [Palette,trackB,hold,ProgrammedMatchingStrip.wire,
    rule,O,empty,strip4,List.forall₂_nil_left_iff,Fits] at h
  obtain ⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,⟨x,_,⟨y,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  exact ⟨(x,y),rfl⟩

theorem sample_c {v : Levels} (h : Palette trackC v) : ∃ t, v=qC t := by
  simp [Palette,trackC,hold,quiet,resetter,pads,
    rule,O,empty,strip4,List.forall₂_nil_left_iff,Fits,List.replicate_succ] at h
  obtain ⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  refine ⟨-x,?_⟩
  simp only [qC,(show ∀ x:F, - -x=x by decide)]

end SafeFind.Raw
