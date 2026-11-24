import PhysicalPnp.TourSwitchRawChart
import PhysicalPnp.TourSwitchChartWork
import PhysicalPnp.TourSwitchRawBranchWork

/-! End-to-end indexed work starting with an unframed word. The parser and
the chart each receive an indexed copy of the input. Rejection of a guessed
chart permits an exact fallback for every other degree-two digraph. -/
namespace PhysicalPnp.TourSwitchRawChart

open TourSwitchChart (Size)
open TourSwitchMerge (Meter)
open TourSwitchRawBranch (destinations sideAllowance)
open TourSwitchWord (encode)
open TourSwitchThree (Vertex Local)

def probeReport (bits : Word) : Meter (Option (Option (List ℕ))) :=
  let m := depth bits
  let n := Size m
  let front := TourSwitchParse.prepare n bits
  let setup := sideAllowance bits.length+front.steps+5
  match front.value with
  | none => ⟨none,setup⟩
  | some s =>
    let raw := bits.toArray
    let readout := TourSwitchChart.metered m s.board (TourSwitchParse.bytes n raw) 0
    let subtotal := setup+4*raw.size+readout.steps+3
    match readout.value with
    | none => ⟨none,subtotal⟩
    | some c =>
      let answer := TourSwitchChartDecision.solve c
      ⟨some (answer.value.map destinations),subtotal+answer.work+3*n+4⟩

theorem probe_value (bits : Word) : (probeReport bits).value=probe bits := by
  cases parsed : TourSwitchParse.parse (Size (depth bits)) bits with
  | none => simp [probeReport,probe,attempt,recognize,TourSwitchParse.prepare_value,parsed]
  | some B =>
    cases chart : TourSwitchChart.discover (depth bits) B
        (TourSwitchParse.bytes _ bits.toArray) 0 <;>
      simp [probeReport,probe,attempt,recognize,TourSwitchParse.prepare_value,parsed,
        TourSwitchParse.schedule,TourSwitchChart.metered_value,chart]

def probeBound (len m : ℕ) :=
  let n := Size m
  sideAllowance len+8*len+500*(n+1)^3+1600*(n+1)^2+24*(m+1)+13*n+34

theorem probe_work (bits : Word) : (probeReport bits).work ≤ probeBound bits.length (depth bits) := by
  have front := TourSwitchParse.prepare_steps (Size (depth bits)) bits
  cases parsed : (TourSwitchParse.prepare (Size (depth bits)) bits).value with
  | none =>
    simp only [probeReport,parsed,probeBound]
    omega
  | some s =>
    have test := TourSwitchChart.metered_bound s.board (TourSwitchParse.bytes _ bits.toArray) 0
    cases chart : (TourSwitchChart.metered (depth bits) s.board (TourSwitchParse.bytes _ bits.toArray) 0).value with
    | none =>
      simp only [probeReport,parsed,chart,List.size_toArray,probeBound]
      omega
    | some c =>
      have decide_ := TourSwitchChartDecision.solve_work c
      simp only [probeReport,parsed,chart,List.size_toArray,probeBound]
      omega

/-- The general search runs only if the graph fails the full chart test. -/
def report (bits : Word) : Meter (Option (List ℕ)) :=
  let quick := probeReport bits
  match quick.value with
  | some ans => ⟨ans,quick.work+1⟩
  | none =>
    let general := TourSwitchRawBranch.report bits
    ⟨general.value,quick.work+general.work+2⟩

theorem report_value (bits : Word) : (report bits).value=solve bits := by
  simp only [report,solve,probe_value,TourSwitchRawBranch.report_value]
  cases probe bits <;> rfl

theorem work_recognized (bits : Word) (known : (probe bits).isSome=true) :
    (report bits).work ≤ probeBound bits.length (depth bits)+1 := by
  obtain ⟨ans,yes⟩ := Option.isSome_iff_exists.mp known
  simpa [report,probe_value,yes] using Nat.add_le_add_right (probe_work bits) 1

theorem work_presented {A : TourSwitchParse.Matrix (Size m)} {e : TourSwitchChart.Raw m ≃ Vertex m}
    {f : Fin (m+1) → Local} (hm : 0<m) (presentation : TourSwitchPresentation.Presents A e f) :
    (report (encode A)).work ≤ probeBound (Size m * Size m) m+1 := by
  have bound := work_recognized _ (probe_recognizes hm presentation)
  rwa [depth_encoded (m := m) A,TourSwitchWord.encode_length] at bound

theorem work_general (bits : Word) : (report bits).work ≤ probeBound bits.length (depth bits) +
    (TourSwitchRawBranch.report bits).work+2 := by
  have quick := probe_work bits
  simp only [report,probe_value]
  cases probe bits <;> dsimp only <;> omega

end PhysicalPnp.TourSwitchRawChart
