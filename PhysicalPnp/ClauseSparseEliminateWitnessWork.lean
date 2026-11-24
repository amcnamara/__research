import PhysicalPnp.ClauseSparseEliminateWork
import PhysicalPnp.ClauseRepairRawWork

/-! Back substitution reads only stored positive rows. Each frame evaluation
uses an indexed Boolean vector. The bound also allows a full vector copy on
every write and charges a final evaluation of the original formula. -/
namespace PhysicalPnp.ClauseSparseEliminate

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)

theorem frame_records {α : Type*} [DecidableEq α] (us : List α) (F : CNF α)
    (f : Frame α) (member : f∈(sweep us F).frames) : LocalCNF.records f.2≤LocalCNF.records F := by
  induction us generalizing F with
  | nil => simp [sweep] at member
  | cons u us ih =>
    cases hit : step F u with
    | none => exact ih F (by simpa [sweep,hit] using member)
    | some m =>
      simp only [sweep,hit,List.mem_cons] at member
      rcases member with rfl | tail
      · rw [(expanded hit).2]
        exact positive_records F u
      · exact (ih m.residual tail).trans (records_le hit)

def restoreReport : List (Frame (Fin n)) → Vector Bool n → Meter (Vector Bool n)
  | [], x => ⟨x,1⟩
  | (u,ps)::fs, x =>
    let tail := restoreReport fs x
    let bit := ClauseRepairRawWork.check tail.value.get ps
    ⟨tail.value.set u (!bit.value),tail.work+bit.work+n+3⟩

theorem restore_value (fs : List (Frame (Fin n))) (x : Vector Bool n) :
    (restoreReport fs x).value=restoreVector fs x := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨u,ps⟩ := f
    simp only [restoreReport,restoreVector,(ClauseRepairRawWork.check_spec ..).1,ih]

theorem restore_work (fs : List (Frame (Fin n))) (x : Vector Bool n) (R : ℕ)
    (bound : ∀f∈fs,LocalCNF.records f.2≤R) :
    (restoreReport fs x).work≤fs.length*(2*R+n+4)+1 := by
  induction fs with
  | nil => simp [restoreReport]
  | cons f fs ih =>
    obtain ⟨u,ps⟩ := f
    have rest := ih (fun f mem => bound f (.tail _ mem))
    have row : LocalCNF.records ps≤R := bound (u,ps) (.head _)
    have readCost := (ClauseRepairRawWork.check_spec ps (restoreReport fs x).value.get).2
    simp only [restoreReport,List.length_cons,Nat.add_mul,one_mul]
    omega

def checkReport (F : CNF (Fin n)) (p : Pass (Fin n)) (x : Vector Bool n) : Meter (Option (Vector Bool n)) :=
  let y := restoreReport p.frames x
  let readout := ClauseRepairRawWork.check y.value.get F
  ⟨if readout.value then some y.value else none,y.work+readout.work+2⟩

theorem check_value (F : CNF (Fin n)) (p : Pass (Fin n)) (x : Vector Bool n) :
    (checkReport F p x).value=checked F p x := by
  simp only [checkReport,checked,(ClauseRepairRawWork.check_spec ..).1,restore_value]

theorem check_work (us : List (Fin n)) (F : CNF (Fin n)) (x : Vector Bool n) :
    (checkReport F (sweep us F) x).work≤us.length*(2*LocalCNF.records F+n+4)+2*LocalCNF.records F+4 := by
  let fs := (sweep us F).frames
  have reclaim := restore_work fs x (LocalCNF.records F) (frame_records us F)
  have frameBound := Nat.mul_le_mul_right (2*LocalCNF.records F+n+4) (frame_count us F)
  have valid := (ClauseRepairRawWork.check_spec F (restoreReport fs x).value.get).2
  change (restoreReport fs x).work+(ClauseRepairRawWork.check (restoreReport fs x).value.get F).work+2≤_
  change fs.length*(2*LocalCNF.records F+n+4)≤_ at frameBound
  omega

end PhysicalPnp.ClauseSparseEliminate
