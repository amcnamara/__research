import PhysicalPnp.IncidenceBagColorTwinsCNF
import PhysicalPnp.IncidenceBagExamplesFiles
import PhysicalPnp.ShellGrowthControlInput

/-! A request on a graph boundary becomes an ordinary closed SAT file by
supplying the complementary hits outside. The twin cycle yields a short raw
source for every demand, including the two outcomes. A separate physical
protocol streams its demand bits through a single inlet. -/
namespace PhysicalPnp.IncidenceBag.Color

theorem restrict_color {es : Edges n} {k : ℕ} {f g : Bits n}
    (ok : Colorable es k g) (sub : ∀ i, f i=true → g i=true) : Colorable es k f := by
  obtain ⟨paint,proper⟩:=ok
  exact ⟨fun i hi => paint i (sub i hi),fun e edge hi hj => proper e edge (sub e.1 hi) (sub e.2 hj)⟩

def completed (es : Edges n) (k : ℕ) (f : Bits n) :=
  Examples.test (layers es k) (Examples.complement f)

theorem completed_iff (es : Edges n) (k : ℕ) (f : Bits n) :
    verdict (completed es k f)=true ↔ (nilBits,f)∈(layers es k).table := by
  rw [completed,Examples.tested]
  constructor
  · rintro ⟨g,row,covers⟩
    apply (colorable_iff ..).mpr (restrict_color ((colorable_iff ..).mp row) ?_)
    intro i on
    rcases covers i with hit|off
    · exact hit
    · simp [Examples.complement,on] at off
  · intro row
    exact ⟨f,row,fun i => by cases h:f i <;> simp [Examples.complement,h]⟩

def file (es : Edges n) (k : ℕ) (f : Bits n) := Examples.word (completed es k f)

theorem file_correct (es : Edges n) (k : ℕ) (f : Bits n) :
    HistoryCNF.BinarySAT (file es k f) ↔ Colorable es k f := by
  rw [file,Examples.word,HistoryCNF.serialize_sat_iff,←Formula.verdict_sat,completed_iff,colorable_iff]

namespace Twins

theorem file_scan (k : ℕ) (f : Bits (Cycle.size k*2)) :
    HistoryCNF.BinarySAT (file (graph k) 2 f) ↔ scan f=true :=
  (file_correct ..).trans ((colorable_iff ..).symm.trans (scan_correct k f).symm)

theorem file_length (k : ℕ) (f : Bits (Cycle.size k*2)) :
    (file (graph k) 2 f).length ≤ Examples.bitBudget (62*Cycle.size k+7) := by
  apply Examples.word_size
  have whole:=Examples.test_nodes (chart k) (Examples.complement f)
  rw [nodes] at whole
  exact whole.trans (by omega)

open ShellGrowthControl

/-- Any deterministic one-bit-per-tick readout of the ordered demand
vector must wait for the last bit, even with arbitrary internal states. -/
theorem serial_lower {V Q : Type} [DecidableEq V] {G : Rooted V} (C : Inlet G Q) (k t : ℕ)
    (correct : ∀ f : Bits (Cycle.size k*2),C.output f t=scan f) : Cycle.size k*2 ≤ t := by
  by_contra! early
  let j : Fin (Cycle.size k*2):=⟨t,early⟩
  let s:=((numbering (Cycle.size k)).symm j).1
  let a : Bits (Cycle.size k*2):=fun v => decide (((numbering (Cycle.size k)).symm v).1 ≠ s)
  let b : Bits (Cycle.size k*2):=Function.update a j true
  have same:=ShellGrowthControl.same_prefix C a b t (fun i before =>
    (Function.update_of_ne (show i≠j from fun eq => by subst i; exact (Nat.lt_irrefl t before)) ..).symm)
  have sp:=congrArg (fun row => C.read (row G.root)) same
  change C.output a t=C.output b t at sp
  rw [correct,correct] at sp
  have yes : scan a=true := (scan_correct k a).mpr ((request k a).mpr
    ⟨s,by simp [a,site]⟩)
  have no : ¬Hole b := by
    rintro ⟨i,left,right⟩
    by_cases eq:i=s
    · obtain ⟨⟨v,z⟩,re⟩:=(numbering (Cycle.size k)).surjective j
      have vEq:v=s := by simp [s,←re]
      cases z
      · simp [b,site,eq,←vEq,re] at left
      · simp [b,site,eq,←vEq,re] at right
    · have bit : site i false≠j := fun h => eq (by simp [s,←h,site])
      change Function.update a j true (site i false)=false at left
      rw [Function.update_of_ne bit] at left
      simp [a,site,eq] at left
  exact no ((request k b).mp ((scan_correct k b).mp (sp ▸ yes)))

end Twins
end PhysicalPnp.IncidenceBag.Color
