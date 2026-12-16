import FrozenSignedResponses
import MovingDefectAtAClockedRead

/-! One set of edge bits is shared across all execution names. The
    control positions form a cycle. All proper signed restrictions lift. -/
namespace FrozenCycle
open Frozen

def differences : Bool → Word → Word
  | _, [] => []
  | a, b :: rest => (a ^^ b) :: differences b rest

def advance : Bool → Word → Word
  | _, [] => []
  | a, d :: ds => (a ^^ d) :: advance (a ^^ d) ds

def endpoint : Bool → Word → Bool
  | a, [] => a
  | _, b :: rest => endpoint b rest

theorem exact (a : Bool) (w : Word) :
    differences a (advance a w) = w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    simp only [advance, differences, ih]
    cases a <;> cases b <;> rfl

theorem telescope (a : Bool) (w : Word) :
    parity (differences a w) = (a ^^ endpoint a w) := by
  induction w generalizing a with
  | nil => cases a <;> rfl
  | cons b w ih =>
    simp only [differences, endpoint, parity, ih]
    cases endpoint b w <;> cases a <;> cases b <;> rfl

def released (h a : Bool) (w : Word) := (differences a w).map (fun v => h && v)

theorem releaseParity (h a : Bool) (w : Word) (loop : endpoint a w = a) :
    parity (released h a w) = false := by
  cases h
  · unfold released
    generalize differences a w = t
    clear loop
    induction t with
    | nil => rfl
    | cons b t ih => simpa only [List.map, parity, Bool.false_and,
        Bool.false_xor] using ih
  · simpa [released,loop] using telescope a w

theorem singleton (h a : Bool) (w : Word) (loop : endpoint a w = a) (n : Nat) :
    released h a w ≠ true :: List.replicate n false := by
  intro yes
  have claim := releaseParity h a w loop
  have zeros : parity (List.replicate n false) = false := by
    clear yes
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ,parity] using ih
  rw [yes,parity,zeros] at claim
  contradiction

theorem proper (p : Pattern) (hole : none ∈ p) :
    ∃ w, endpoint false w = false ∧ fits p (released true false w) := by
  let w := advance false (finish p false)
  have e : differences false w = finish p false := exact _ _
  obtain ⟨fit,even⟩ := completion p false
  have close := telescope false w
  rw [e,even hole] at close
  exact ⟨w,by simpa using close.symm,by simpa [released,e] using fit⟩

/-- If the lines of the claimed proof survive on every compatible
virtual run, the older edge extension lemma rules it out. -/
theorem noProjection {V E : Type} (G : ClockedReads.Graph V E)
    (p : Pattern) (hole : none ∈ p)
    (lift : ∀ w, endpoint false w = false → fits p (released true false w) →
      ∃ A : ClockedReads.Attempt G, ClockedReads.passes G A) : False := by
  obtain ⟨w,loop,fit⟩ := proper p hole
  obtain ⟨A,h⟩ := lift w loop fit
  exact ClockedReads.noCommonProof G A h

end FrozenCycle

#print axioms FrozenCycle.singleton
#print axioms FrozenCycle.proper
#print axioms FrozenCycle.noProjection
