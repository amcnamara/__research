import PhysicalPnp.TourSwitchLaneGap
import PhysicalPnp.TourSwitchRegularizationWork

/-! The input to this reader is one list of raw adjacency bits. It finds
the dimension, splits the word into its two row blocks, and reads their
composed orbit. Correctness is proved on the promised permutation files.
The indexed-operation bound applies to every word. -/
namespace PhysicalPnp.TourSwitchLaneWholeFile
open TourSwitchLaneChannel (LanePerm file half scan)
open private findSquare findSquare_spec square_value from PhysicalPnp.TourSwitchRegularizationWork

def report (bits : Word) : TourSwitchMerge.Meter Bool :=
  let L:=bits.length
  let dimension:=findSquare L (List.range (L+1))
  let setup:=dimension.work+3*L+7
  match dimension.value with
  | none=>⟨false,setup⟩
  | some n=>
    let k:=n/2
    if n=2*k then
      let midpoint:=L/2
      let run:=scan k (bits.take midpoint) (bits.drop midpoint)
      ⟨run.value,setup+3*midpoint+run.work+5⟩
    else ⟨false,setup+3⟩

theorem report_file (p r : LanePerm k) :
    (report (file p r)).value=(scan k (half 0 p) (half 1 r)).value := by
  let bits:=file p r
  have shape : (2*k)*(2*k)=bits.length := by rw [TourSwitchLaneChannel.file_length]; ring
  have size : (findSquare bits.length (List.range (bits.length+1))).value=some (2*k) :=
    (square_value _).trans ((TourSwitchWord.square_iff _ _).2 shape)
  have middle : bits.length/2=(half 0 p).length := by
    rw [TourSwitchLaneChannel.file_length,TourSwitchLaneChannel.half_length]
    omega
  have left : bits.take (bits.length/2)=half 0 p := by rw [middle]; simp [bits,file]
  have right : bits.drop (bits.length/2)=half 1 r := by rw [middle]; simp [bits,file]
  change (report bits).value=_
  simp only [report,size,show 2*k/2=k by omega,if_true,left,right]

theorem file_iff (p r : LanePerm k) :
    (report (file p r)).value=true ↔ TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (2*k) (file p r)) := by
  rw [report_file,TourSwitchLaneChannel.scan_file]

theorem gap_iff (x y : TourSwitchLaneIndex.Bits m) :
    (report (TourSwitchLaneGap.input x y)).value=true ↔ ∀i,x i=true → y i=false :=
  (file_iff _ _).trans (TourSwitchLaneGap.tour_iff x y)

/-- Length traversal and candidate-side allocation are charged at three
operations per input bit before square testing. Splitting charges two
operations for visiting and copying each prefix cell plus one for passing
it in drop. The scan's own ledger includes the indexed stores and orbit.
Index arithmetic counts one operation on O(log(L+2))-bit integers. -/
theorem report_work (bits : Word) : (report bits).work≤64*(bits.length+1) := by
  let L:=bits.length
  have search:=(findSquare_spec L (List.range (L+1))).2
  rw [List.length_range] at search
  change (report bits).work≤64*(L+1)
  unfold report
  dsimp only
  cases h : (findSquare L (List.range (L+1))).value with
  | none=>
    change (findSquare L (List.range (L+1))).work+3*L+7≤64*(L+1)
    omega
  | some n=>
    dsimp only
    let k:=n/2
    have square : n*n=L := (TourSwitchWord.square_iff _ _).1 ((square_value L).symm.trans h)
    by_cases even : n=2*k
    · have shape : L=4*k^2 := by rw [←square,even]; ring
      have run:=TourSwitchLaneChannel.scan_work k (bits.take (L/2)) (bits.drop (L/2))
      have split_len : (bits.take (L/2)).length+(bits.drop (L/2)).length=L := by
        simpa only [List.length_append] using congrArg List.length (List.take_append_drop (L/2) bits)
      rw [split_len] at run
      rw [if_pos (show n=2*(n/2) from even)]
      change (findSquare L (List.range (L+1))).work+3*L+7+3*(L/2)+
        (scan k (bits.take (L/2)) (bits.drop (L/2))).work+5≤64*(L+1)
      have linear : k≤k^2 := by simpa [pow_two] using Nat.le_mul_self k
      omega
    · rw [if_neg (show ¬n=2*(n/2) from even)]
      change (findSquare L (List.range (L+1))).work+3*L+7+3≤64*(L+1)
      omega

end PhysicalPnp.TourSwitchLaneWholeFile
