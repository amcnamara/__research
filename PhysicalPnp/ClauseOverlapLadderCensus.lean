import PhysicalPnp.ClauseOverlapLadderShape
import PhysicalPnp.ClauseParityTrellis
import PhysicalPnp.SpectralRawFormula

/-! Replay the public sparse parity optimizer on the serialized ladder words.
States and attempts count one actual trellis report. -/
namespace PhysicalPnp.ClauseOverlapLadder

open LocalReferenceSpin (Formula)
open ClauseParityEnergy (moving supports desired weights)
open ParityTrellisSearch (report Entry result)

structure Trial where
  bits : ℕ
  movingTerms : ℕ
  rank : ℕ
  checks : ℕ
  entries : ℕ
  attempts : ℕ
  answer : Bool
  deriving Repr, DecidableEq, BEq

/-- Share the final bank between the counters and the minimizer's witness read. -/
def measure (bits : ℕ) (F : Formula n) : Trial :=
  let ts := moving (ClauseWalsh.table F)
  let P := ParityBasis.compile (supports ts)
  let want := desired ts
  P.withInputs want fun cols target =>
    let bank := report cols (weights ts) target (supports ts).length
    let best := (bank.rows.argmin Entry.price).map result
    let x := match best with
      | some r => P.recoverVector (ParityBasis.add want r.read)
      | none => Vector.replicate n false
    ⟨bits,ts.length,P.rank,P.checks,bank.entries,bank.attempts,F.eval x.get⟩

theorem measure_answer (bits : ℕ) (F : Formula n) :
    (measure bits F).answer = ClauseParityTrellis.decideFormula F := by
  simp only [measure,ClauseParityTrellis.decideFormula,ClauseParityTrellis.minimizerVector,
    ClauseParityTrellis.fixTermsVector,ParityBasis.Plan.withInputs_eq,ParityTrellisSearch.search]
  rfl

def trial (a d : Word b) : Option Trial :=
  let raw := HistoryCNF.serialize (formula a d)
  (SpectralRawFormula.parse raw).map fun p => measure raw.length p.formula

theorem trial_answer (hb : 0<b) (a d : Word b) : ∃ r,trial a d=some r ∧
    (r.answer=true ↔ total a=total d) := by
  let w := HistoryCNF.serialize (formula a d)
  let p := SpectralRawFormula.pack ((formula a d).relabel Fin.val)
  have parsed : SpectralRawFormula.parse w=some p := by simp [SpectralRawFormula.parse,w,p,HistoryCNF.parse_serialize]
  refine ⟨measure w.length p.formula,?_,?_⟩
  · change (SpectralRawFormula.parse w).map _ = _
    rw [parsed]; rfl
  · rw [measure_answer,ClauseParityTrellis.decideFormula_correct]
    have model : HistoryCNF.BinarySAT w ↔ ∃ x,p.formula.eval x=true := by
      simpa [parsed] using SpectralRawFormula.parse_sat w
    rw [←model,HistoryCNF.serialize_sat_iff,joined_sat_iff hb]

/-- Matched inputs at five sizes. The public parser sees just the ordinary bits. -/
def trials := [1,2,4,8,16].map fun b =>
  let left := fun _ : Fin b => false
  (trial left (marker b false),trial left (marker b true))

private def matched (bits terms states attempts : ℕ) : Option Trial × Option Trial :=
  let r : Trial := ⟨bits,terms,terms-1,1,states,attempts,true⟩
  (some r,some {r with answer := false})

#guard trials == [matched 601 6 12 22, matched 881 8 16 30, matched 1473 12 24 46,
  matched 2785 20 40 78, matched 5761 36 72 142]

end PhysicalPnp.ClauseOverlapLadder
