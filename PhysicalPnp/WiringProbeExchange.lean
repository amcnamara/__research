import PhysicalPnp.WiringNinePhaseRaw
import PhysicalPnp.SharingCircleSize

/-! Two twelve-station files differ by exchanging the destinations of
rows zero and ten. Every reduced row still has three distinct sites.
The negative equations admit signed integers but no natural numbers. -/
namespace PhysicalPnp.WiringProbeExchange

open SharingCircle (Order rot Reduced)
open WiringNinePhase (Affine)

private def unsatisfied : Order 12 where
  toFun := ![2,5,0,1,6,9,11,10,4,8,3,7]
  invFun := ![2,3,0,10,8,1,4,11,9,5,7,6]
  left_inv := by decide
  right_inv := by decide

def wiring (live : Bool) : Order 12 :=
  if live then (Equiv.swap 0 10).trans unsatisfied else unsatisfied

def file (live : Bool) : Word := SharingCircle.word (rot 12) (wiring live)

private def selected (i : Fin 12) : Bool := decide (i=3 ∨ i=5 ∨ i=8 ∨ i=11)

theorem positive : Reduced (rot 12) (wiring true) selected := by
  unfold Reduced
  decide

/-- The repeated entries that would immediately force a wire value in one
row are absent. The unordered triples themselves are distinct as well. -/
def sites (live : Bool) (i : Fin 12) : Finset (Fin 12) := {i,rot 12 i,wiring live i}

theorem simple_rows : ∀ live, (∀ i, (sites live i).card=3) ∧
    (∀ i j, sites live i=sites live j → i=j) := by decide

/-- Subtracting the first three rows gives x₀=x₅ and x₁=x₃.
The fourth row then forces x₁=0. Rows four, five, and eight conflict. -/
theorem no_natural (x : Fin 12 → ℕ) : ¬ Affine ℕ (rot 12) (wiring false) x := by
  intro h
  have r0 : x 0+x 1+x 2=1 := h 0
  have r1 : x 1+x 2+x 5=1 := h 1
  have r2 : x 2+x 3+x 0=1 := h 2
  have r3 : x 3+x 4+x 1=1 := h 3
  have r4 : x 4+x 5+x 6=1 := h 4
  have r5 : x 5+x 6+x 9=1 := h 5
  have r8 : x 8+x 9+x 4=1 := h 8
  omega

theorem file_iff (live : Bool) : HistoryCNF.BinarySAT (file live) ↔ live=true := by
  rw [file,SharingCircle.word_iff]
  cases live with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨selected,positive⟩⟩
  | false =>
    refine ⟨?_,by simp⟩
    rintro ⟨a,h⟩
    exact (no_natural (fun i => (a i).toNat) h).elim

def signed (i : Fin 12) : ℤ := ![0,0,1,0,1,0,0,1,-1,1,1,0] i

theorem signed_rows : Affine ℤ (rot 12) (wiring false) signed := by
  unfold Affine
  decide

/-- Includes the auxiliary copy rows in every supported spelling of the file. -/
theorem feasible (R : Type*) [Ring R] (live : Bool) {name : SharingCircle.Site 12 ↪ ℕ} {w : Word}
    (spells : WiringNinePhase.Raw.Spells (rot 12) (wiring live) name w) :
    WiringNinePhase.Raw.Feasible R w := by
  apply (WiringNinePhase.Raw.feasible_iff spells).mpr
  cases live with
  | false =>
    refine ⟨fun i => (signed i : R),fun i => ?_⟩
    simpa only [Int.cast_add,Int.cast_one] using congrArg (fun z : ℤ => (z:R)) (signed_rows i)
  | true =>
    refine ⟨fun i => ((selected i).toNat : R),fun i => ?_⟩
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun z : ℕ => (z:R)) (positive i)

theorem same_length : (file true).length=(file false).length := SharingCircle.same_length ..

end PhysicalPnp.WiringProbeExchange
