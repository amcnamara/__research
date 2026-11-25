import PhysicalPnp.AnchoredPhaseReaderWork
import PhysicalPnp.AnchoredPhaseGridReadout
import PhysicalPnp.AnchoredPhaseGridLatency
import PhysicalPnp.ExplicitZeroResolution

/-! Write a single measured flag whenever the phase search recognizes a
verdict. The same physical port then works on every recognized spelling. -/
namespace PhysicalPnp.AnchoredPhaseGrid.Field

open AnchoredPhaseReader (read)
open ClauseEnergyPolynomial (Meter)

def compile (w : Word) : Meter (Option Word) :=
  let result := AnchoredPhaseReader.Work.rawReport w
  ⟨result.value.bit.map (fun b => [b]),result.work+2⟩

theorem value (w : Word) : (compile w).value = (read w).map (fun b => [b]) := by
  simp [compile,AnchoredPhaseReader.Work.raw_value,AnchoredPhaseReader.read]

theorem work (w : Word) : (compile w).work ≤ 212*(w.length+1)^4+2 :=
  Nat.add_le_add_right (AnchoredPhaseReader.Work.raw_work w) 2

theorem faithful_on_output (w ys : Word) (sent : (compile w).value=some ys) :
    ys=ExplicitZeroTape.single w := by
  cases h : read w with
  | none => simp [value,h] at sent
  | some b =>
    have output : [b]=ys := Option.some.inj (by simpa only [value,h,Option.map_some] using sent)
    have same : HistoryCNF.binarySATLanguage w=b :=
      Bool.eq_iff_iff.mpr ((HistoryCNF.binarySATLanguage_correct w).trans (AnchoredPhaseReader.read_sound w b h))
    simpa only [ExplicitZeroTape.single,same] using output.symm

theorem port (w ys : Word) (sent : (compile w).value=some ys) (y reading : ℝ)
    (location : |y-3/4| ≤ 1/32) (meter : |reading-ExplicitZeroTape.field ys y| ≤ 1) :
    (HistoryCNF.BinarySAT w → reading ≤ -1/2) ∧ (¬ HistoryCNF.BinarySAT w → 1/2 ≤ reading) := by
  rw [faithful_on_output w ys sent] at meter
  exact ExplicitZeroTape.resolution w y reading location meter

theorem of_certified (result : Readout.Certified w b) : (compile w).value=some [b] := by
  simp [value,result.decision]

theorem matched (k : ℕ) (b : Bool) : (compile (Pins.matched k b)).value=some [b] :=
  of_certified (Readout.matched_certified k b)

theorem late (k : ℕ) (b : Bool) : (compile (Latency.late k b)).value=some [b] := by
  apply of_certified
  let name : Var (k+3) ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  apply Readout.matched k b name
  let F := formula (k+3) ++ Latency.boundary k b
  have rows : (Readout.matchedFormula k b).Perm F := by
    change (Latency.boundary k b ++ formula (k+3)).Perm (formula (k+3) ++ Latency.boundary k b)
    exact List.perm_append_comm
  exact ⟨F.relabel Fin.val,F.relabel Fin.val,HistoryCNF.parse_serialize F,
    rows.map _,List.forall₂_same.mpr fun c _ => List.Perm.refl c⟩

end PhysicalPnp.AnchoredPhaseGrid.Field
