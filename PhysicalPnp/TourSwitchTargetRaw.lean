import PhysicalPnp.TourSwitchTargetProduct
import PhysicalPnp.TourSwitchFlagClockGraph
import PhysicalPnp.TourSwitchFlagWord

/-! An ordered optional permutation product becomes an ordinary loop-free
two-in/two-out adjacency file. Private subdivision sites enforce the common
choice on the two instructions and on all lanes of each input generator.
No flags are supplied to the output verifier. The polynomial size bound
uses the number of explicitly named points and permutations. -/
namespace PhysicalPnp.TourSwitchTarget

open Equiv Equiv.Perm
open TourSwitchFlagClock (selected)
open TourSwitchFlagSync (ordinaryWord)

def width (n k : ℕ) := (2*k+4+1)*(2*(n*n))

def numbering (n k : ℕ) : ClockSite n k ≃ Fin (width n k) :=
  ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

/-- Materialize the instruction vector before indexing it at graph rows. -/
def graph (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) : TourSwitchFlagSync.Board (width n k) :=
  let data : Vector _ (2*k+4+1) := ⟨(code gs goal).toArray,by simp [code_length]⟩
  TourSwitchFlagClock.board (numbering n k) data.get

theorem graph_iff (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    TourSwitchFlagSplice.OrdinaryTour (graph gs goal).off (graph gs goal).on ↔
      ∃ bits,selected gs bits=goal := by
  change TourSwitchFlagSplice.OrdinaryTour (TourSwitchFlagClock.board _ (program gs goal)).off
    (TourSwitchFlagClock.board _ (program gs goal)).on ↔ _
  rw [TourSwitchFlagClock.board_iff]
  apply exists_congr
  intro f
  rw [← TourSwitchFlagClock.clock_selected]
  exact product_iff gs goal f

theorem graph_size (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    (graph gs goal).size ≤ 2*width n k := TourSwitchFlagClock.board_size _ _

def word (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) : Word :=
  let out := graph gs goal
  ordinaryWord out.off out.on

theorem raw_iff (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    (TourSwitchRawBranch.solve (word gs goal)).isSome=true ↔ ∃ bits,selected gs bits=goal :=
  (TourSwitchFlagSync.ordinaryWord_iff _ _).trans (graph_iff gs goal)

theorem raw_regular (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    (TourSwitchWord.decode (word gs goal)).isSome=true := TourSwitchFlagSync.ordinaryWord_regular _ _

theorem raw_size (gs : Fin k → Perm (Fin n)) (goal : Perm (Fin n)) :
    (word gs goal).length ≤ (max 5 (4*(2*k+5)*n^2))^2 := by
  have vertices := graph_size gs goal
  have count : 2*width n k=4*(2*k+5)*n^2 := by unfold width; ring
  rw [count] at vertices
  exact (TourSwitchFlagSync.ordinaryWord_size _ _).trans (Nat.pow_le_pow_left (max_le_max_left 5 vertices) _)

end PhysicalPnp.TourSwitchTarget
