import PhysicalPnp.ProjectionPaddingCensus
import PhysicalPnp.FiniteObservation

/-! A single fixed, effectively enumerable promise on actual raw inputs.
Its bounded tests are unconditional. Whether they keep producing files is
equivalent to the unresolved ordinary complexity-class separation. -/
namespace PhysicalPnp.ProjectionPadding.Experiment

open Diagonal (Width)
open ProjectionPaddingReaders (reader reader_inP covers)

def sample (bound stage : ℕ) := Census.sample reader bound stage
def Reported (x : Word) := Census.Listed reader x
def Correct (L : Language) := ∀ x, Reported x → L x=HistoryCNF.binarySATLanguage x

theorem subpower (d : ℕ) : ∃ cutoff, ∀ x, Reported x → cutoff≤x.length → (Width x)^d≤x.length :=
  Census.subpower reader d

theorem one_per_length {x y : Word} (hx : Reported x) (hy : Reported y) (size : x.length=y.length) : x=y :=
  Census.one_per_length hx hy size

theorem advice : ∃ bit : ℕ → Bool, ∀ x, Reported x → bit x.length=HistoryCNF.binarySATLanguage x :=
  Census.advice_bit reader

theorem reader_iff : (∃ L : Language, InP L ∧ Correct L) ↔ PEqualsNP := by
  constructor
  · rintro ⟨L,fast,agrees⟩
    by_contra apart
    obtain ⟨i,rep⟩ := covers L fast
    let stage:=Nat.pair i 0
    obtain ⟨b,x,found⟩ := Census.reaches reader_inP apart stage
    have miss := (Census.report found).1
    simp only [stage,Nat.unpair_pair,rep] at miss
    exact miss (agrees x ⟨stage,b,found⟩)
  · intro equal
    exact ⟨_,HistoryWriter.Reduction.raw_sat_iff.mpr equal,fun _ _ => rfl⟩

/-- Every natural-number stage eventually produces a word precisely on the
separation side. A fixed bound and stage always terminate on either side. -/
theorem all_stages_iff : (∀ i, ∃ b x, sample b i=some x) ↔ ¬PEqualsNP := by
  refine ⟨?_,Census.reaches reader_inP⟩
  intro all equal
  obtain ⟨i,rep⟩ := covers _ (HistoryWriter.Reduction.raw_sat_iff.mpr equal)
  obtain ⟨b,x,found⟩ := all (Nat.pair i 0)
  have wrong := (Census.report found).1
  simp [rep] at wrong

/-- Equality makes the entire report set finite. Under separation the
test keeps finding longer records while every power-width bound holds
eventually. No bound on the effort of finding the next word follows. -/
theorem bounded_iff : (∃ cutoff, ∀ x, Reported x → x.length≤cutoff) ↔ PEqualsNP := by
  constructor
  · rintro ⟨cutoff,bound⟩
    apply reader_iff.mp
    refine ⟨_,FiniteObservation.truncated_inP HistoryCNF.binarySATLanguage cutoff,?_⟩
    intro x hx
    simp [FiniteObservation.truncated,bound x hx]
  · intro equal
    obtain ⟨i,rep⟩ := covers _ (HistoryWriter.Reduction.raw_sat_iff.mpr equal)
    let stop:=Nat.pair i 0
    obtain ⟨cap,prior⟩ := Census.prefix_bound reader stop
    refine ⟨cap,?_⟩
    rintro x ⟨stage,b,ok⟩
    by_cases before : stage<stop
    · exact (prior stage before b x ok).le
    · obtain ⟨y,found⟩ := Census.earlier (Nat.le_of_not_gt before) ok
      have wrong := (Census.report found).1
      simp [stop,rep] at wrong

end PhysicalPnp.ProjectionPadding.Experiment
