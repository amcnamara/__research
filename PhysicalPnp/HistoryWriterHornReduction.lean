import PhysicalPnp.HistoryWriterLongInputs
import PhysicalPnp.HistoryWriterHorn
import PhysicalPnp.ReversibleLineRawSAT

/-! Even a polynomially vanishing concentration of non-Horn clauses in an
actual local history suffices for the fixed-language separation test. The
exponent is fixed before the reducing machine and its clock are chosen. -/
namespace PhysicalPnp.HistoryWriter.Horn

open Reduction

/-- A promise checked on the ordinary parsed numerical formula. The measure
of size here is the number of clauses, independent of variable spellings. -/
def Promise (power : ℕ) (file : Word) : Prop :=
  ∃ F, HistoryCNF.parse file = some F ∧ widthFour F ∧ (exceptions F)^power ≤ F.length

theorem many_one {L : Language} (np : InNP L) (power cutoff : ℕ) :
    ∃ f : Word → Word, MachineReduction.Writes f ∧ ∀ x,
      cutoff < (f x).length ∧ Promise power (f x) ∧ L x = HistoryCNF.binarySATLanguage (f x) := by
  obtain ⟨V,s,t,total,accept⟩ := np
  let extra := (2*s)^power + Polynomial.C cutoff
  let p := t+extra
  refine ⟨output V s p,writes V s p,fun x => ?_⟩
  let n := x.length
  let w := s.eval n
  let d := 2*(p.eval n+n+w+1)+1
  let z := 2*p.eval n+n+w+3
  have clock : p.eval n = t.eval n + ((2*w)^power + cutoff) := by simp [p,extra,w]
  have long : cutoff < d := by dsimp [d]; omega
  have room : (2*w)^power ≤ d := by dsimp [d]; omega
  have size := depth_lt_file_length V.device (HistoryCNF.siteIndex V) x w d z
  have shape := profile V.device (HistoryCNF.siteIndex V) x w d z
  refine ⟨long.trans size,⟨_,Logical.parse ..,shape.2.1,?_⟩,
    Bool.eq_iff_iff.mpr ((accept x).trans (extra_correct V s t extra x (total x)).symm)⟩
  rw [shape.1]
  exact room.trans shape.2.2

open ReversibleLine.Uniform

/-- A uniformly generated local device may be arbitrary off this promise
and below the cutoff. Correct answers on the promised tail suffice. -/
theorem equality_of_promise (C : Description) (power cutoff : ℕ) (correct : ∀ y : Word,
    cutoff < y.length → Promise power y → C.verdict y = HistoryCNF.binarySATLanguage y) : PEqualsNP := by
  have machine : InP C.verdict := (inP_iff _).mpr ((recognizes_iff_exact _).mpr ⟨C,fun _ => rfl⟩)
  intro L
  refine ⟨p_subset_np,fun np => ?_⟩
  obtain ⟨f,written,spec⟩ := many_one np power cutoff
  have eq : L = C.verdict ∘ f := funext (fun x =>
    (spec x).2.2.trans (correct (f x) (spec x).1 (spec x).2.1).symm)
  rw [eq]
  exact MachineReduction.pullback f written machine

theorem separation_iff (power : ℕ) : ¬PEqualsNP ↔ ∀ (C : Description) (cutoff : ℕ),
    ∃ y : Word, cutoff < y.length ∧ Promise power y ∧ C.verdict y ≠ HistoryCNF.binarySATLanguage y := by
  classical
  constructor
  · intro sep C cutoff
    by_contra! agree
    exact sep (equality_of_promise C power cutoff agree)
  · intro failures eq
    obtain ⟨C,correct⟩ := (recognizes_iff_exact _).mp (raw_sat_iff.mpr eq)
    obtain ⟨y,_,_,wrong⟩ := failures C 0
    exact wrong (correct y)

end PhysicalPnp.HistoryWriter.Horn
