import PhysicalPnp.ClauseCubicGaugeSolver
import PhysicalPnp.ClauseCubicGaugeFormula
import PhysicalPnp.ClauseThermalPinReconstructionArray

/-! A public clause file and bounded-error order-three readings give the
same orientation constraints. The measured implementation accesses the
rounded bank directly for each pair or cubic coefficient. -/

namespace PhysicalPnp.ClauseCubicGauge

open LocalReferenceSpin (Formula)
open ClauseWalshTemplate (records coefficient)
open ClauseThermalPinTomography (WidthAtMost)
open ClauseThermalPinReconstruction (reading invert)
open ClauseThermalPinReconstruction.ArrayDecoder (Bank address sample)

abbrev Close (F : Formula n) (read : Support n→ℚ) :=
  ∀ s : Support n,s.card≤3 → |read s-reading F s|<1/16

theorem records_cubic (F : Formula n) : Cubic (records F) := by
  intro t ht
  have mem := List.mem_map_of_mem (f:=Prod.fst) ht
  rw [ClauseWalshTemplate.record_supports] at mem
  exact (ClauseWalshTemplate.mem_slots t.1).mp mem

def formulaGauge (F : Formula n) := findGauge (records F)

theorem formula_face (F : Formula n) (width : WidthAtMost F 3) (g : Bits n) :
    Submodular (fun x=>ClauseWalsh.evaluate (switch g x) (records F)) ↔
      Submodular (fun x=>(EqualityChainCut.violations (switchedFormula g F) x:ℤ)) := by
  simp only [ClauseWalshTemplate.exact F width,←switch_formula_violations]
  exact submodular_scale _ (by decide)

theorem formulaGauge_sound (F : Formula n) (width : WidthAtMost F 3) (g : Vector Bool n)
    (hit : formulaGauge F=some g) :
    Submodular (fun x=>(EqualityChainCut.violations (switchedFormula (fun i=>g[i.val]) F) x:ℤ)) :=
  (formula_face F width _).mp (findGauge_sound _ (records_cubic F) _ hit)

theorem formulaGauge_complete (F : Formula n) (width : WidthAtMost F 3) :
    (∃g,formulaGauge F=some g) ↔ ∃g,Submodular (fun x=>(EqualityChainCut.violations (switchedFormula g F) x:ℤ)) := by
  simp only [formulaGauge,findGauge_complete _ (records_cubic F),formula_face F width]

def measuredCoefficient (buf : Bank n) (s : Support n) : ℤ := invert (fun t=>buf[(address t).val]) 3 s

theorem measuredCoefficient_eq (F : Formula n) (width : WidthAtMost F 3)
    (read : Support n→ℚ) (close : Close F read) (s : Support n) (small : s.card≤3) :
    measuredCoefficient (sample read) s=coefficient F s := by
  apply ClauseThermalPinReconstruction.invert_correct _ _ _ 3 small
  intro t sub
  have ht := (Finset.card_le_card sub).trans small
  rw [ClauseThermalPinReconstruction.ArrayDecoder.sample_at read t ht]
  exact ClauseThermalPinReconstruction.ticks_of_close
    (ClauseThermalPinReconstruction.subset_sum F width t) (close t ht)

def bankGauge (buf : Bank n) : Option (Vector Bool n) :=
  GroundReadoutBinarySolver.solve (constraintsFrom (measuredCoefficient buf))

theorem measured_constraints (F : Formula n) (width : WidthAtMost F 3) (read : Support n→ℚ)
    (close : Close F read) :
    constraintsFrom (measuredCoefficient (sample read))=constraints (records F) := by
  apply constraintsFrom_congr
  intro s small
  rw [measuredCoefficient_eq F width read close s small,ClauseWalshTemplate.record_coeff F width]

theorem bankGauge_eq (F : Formula n) (width : WidthAtMost F 3) (read : Support n→ℚ)
    (close : Close F read) : bankGauge (sample read)=formulaGauge F :=
  congrArg GroundReadoutBinarySolver.solve (measured_constraints F width read close)

theorem binary_work_bound (ts : ClauseWalsh.Terms n) :
    GroundReadoutBinarySolver.work (constraints ts) ≤
      32*(4*n*n+1)*(n+1)^2+128*(n+1)^3 := by
  apply (GroundReadoutBinarySolver.work_bound _).trans
  gcongr
  exact constraint_bound ts

end PhysicalPnp.ClauseCubicGauge
