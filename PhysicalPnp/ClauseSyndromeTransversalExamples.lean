import PhysicalPnp.ClauseSyndromeTransversalClasses
import PhysicalPnp.ClauseSyndromeTransversalExchange

/-! Small boards exercising the fixed-rail reader, the role of repeated and
zero rails, and the effect of a linear dependency between different components. -/
namespace PhysicalPnp.ClauseSyndrome.Transversal.Examples

/-- All three cells offer the hub {0,1}, with one cell reversing its rails. -/
def star : List (Cell 3) := [⟨{0,1},{0}⟩,⟨{0,1},{1}⟩,⟨{2},{0,1}⟩]

theorem star_settings : Graph.joined (Independent.axisCells star)=true ∧
    (Independent.basis star).length=4 ∧ star.length=3 ∧
    Independent.recognized star=false ∧ outputs star=Finset.univ := by
  refine ⟨by decide +kernel,by decide +kernel,rfl,?_,by decide +kernel⟩
  apply Bool.eq_false_iff.mpr
  apply mt ((Independent.check_iff _).mp)
  rw [show Independent.basis star=[({0} : Signal 3),{1},{2},{0,1}] by decide +kernel]
  simp only [Independent.Free]
  decide +kernel

/-- The same target defeats both uniform rail choices. Mixed temporary columns
and the connected matching setup each find one installation covering all eight. -/
theorem star_readers :
    (Rails.write (Rails.fixed star false) {0,2}).isSome=false ∧
    (Rails.write (Rails.fixed star true) {0,2}).isSome=false ∧
    (xorPrepare star).isSome=true ∧ (install star).isSome=true ∧
    ∀t : Signal 3,(solve star t).isSome=true := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    apply mt ((Rails.fixed_iff ..).mp)
    decide +kernel
  · apply Bool.eq_false_iff.mpr
    apply mt ((Rails.fixed_iff ..).mp)
    decide +kernel
  · apply (prepare_iff _).mpr
    decide +kernel
  · apply (install_connected _ ((Graph.joined_iff _ (Independent.aligned star)).mp star_settings.1)).mpr
    exact Or.inl fun free=>Bool.noConfusion (star_settings.2.2.2.1.symm.trans ((Independent.check_iff _).mpr free))
  · intro t
    apply (tested_solve _ star_settings.1 _).mpr
    rw [star_settings.2.2.2.2]
    exact Finset.mem_univ _

def single : List (Cell 2) := [⟨{0},{1}⟩]
def grounded : List (Cell 2) := [⟨{0},∅⟩,⟨{0},{1}⟩,⟨∅,∅⟩]
def looped : List (Cell 2) := [⟨{0},{1}⟩,⟨{1},{1}⟩,⟨∅,∅⟩]
def parallel : List (Cell 2) := [⟨{0},{1}⟩,⟨{0},{1}⟩]

/-- A lone two-label cell loses just their sum. A grounded cell, a self-loop,
or a parallel cell can fill the shortage. A doubly empty cell adds no capacity. -/
theorem exceptional_rails :
    outputs single=(Finset.univ.erase {0,1}) ∧
    outputs grounded=Finset.univ ∧ outputs looped=Finset.univ ∧ outputs parallel=Finset.univ ∧
    (neighborhood (Independent.axisCells grounded) Finset.univ).card=2 ∧
    (neighborhood (Independent.axisCells looped) Finset.univ).card=2 := by decide +kernel

/-- Two parallel cells on one component, and a different component with one
cell offering the last two Gaussian generators. -/
def apart : List (Cell 3) := [⟨{0},{1}⟩,⟨{0},{1}⟩,⟨{2},{0,2}⟩]

def alternateBank : List (Cell 3 × Bool) :=
  [(⟨{0},{1}⟩,false),(⟨{0},{1}⟩,true),(⟨{2},{0,2}⟩,false)]

private theorem gauss_table (xs : List (Signal r)) (t : Signal r) :
    gauss xs t=decide (t∈span xs) := Bool.eq_iff_iff.mpr (by simp [gauss_iff])

private def selectionTable : (xs : List (Signal r))→Signal xs.length
  | []=>∅
  | a::xs=>Fiber.prependBit (!decide (a∈span xs)) (selectionTable xs)

private theorem selection_eq (xs : List (Signal r)) : selected xs=selectionTable xs := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change Fiber.prependBit (!gauss xs a) (selected xs)=_
    rw [gauss_table,ih]
    rfl

/-- All eight targets have a common fixed installation. The suffix-first
Gaussian basis asks for both rails of the last cell. Its target-specific
Gaussian word does the same on {0}, which the first cell offers directly. -/
theorem disconnected :
    Graph.joined (Independent.axisCells apart)=false ∧
    alternateBank.map Prod.fst=apart ∧ covers alternateBank=true ∧
    outputs apart=Finset.univ ∧
    (install apart).isSome=false ∧ (solve apart {0}).isSome=false := by
  refine ⟨by decide +kernel,rfl,(covers_iff _).mpr (by decide +kernel),by decide +kernel,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hit
    have request := (Axis.matching_iff _ (Independent.aligned apart) _).mpr ((install_iff _).mp hit)
    rw [selection_eq] at request
    exact (by decide +kernel : selectionTable (Independent.basis apart)∉outputs (Independent.axisCells apart)) request
  · let u : Signal (Independent.basis apart).length :=
      Finset.univ.filter (fun i : Fin (Independent.basis apart).length => 2 ≤ i.val)
    have bits : (Rails.chooseBits (Independent.basis apart) {0}).value=some [false,false,true,true] := by
      rw [show Independent.basis apart=[({0} : Signal 3),{1},{2},{0,2}] by decide +kernel]
      simp only [Rails.chooseBits,gauss_table]
      decide +kernel
    have found : Independent.coordinates apart {0}=some u := by
      unfold Independent.coordinates Independent.targetFor
      rw [bits]
      dsimp only [u]
      decide +kernel
    change Independent.targetFor (Independent.basis apart) {0}=some u at found
    change (Independent.solveWith (Independent.basis apart) apart {0}).isSome=false
    rw [Independent.solveWith,found]
    change (Axis.solve (Independent.axisCells apart) u).isSome=false
    apply Bool.eq_false_iff.mpr
    intro hit
    exact (by decide +kernel : u∉outputs (Independent.axisCells apart))
      ((Axis.complete _ (Independent.aligned apart) u).mp hit)

end PhysicalPnp.ClauseSyndrome.Transversal.Examples
