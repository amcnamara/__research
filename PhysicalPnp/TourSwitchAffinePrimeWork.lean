import PhysicalPnp.TourSwitchAffinePrimeGraph

/-! The charted word reader charges an indexed lookup for each access
to the supplied coordinate labels, their inverse and the three field
coefficients. One prime-field addition, multiplication or equality is
one operation. The public word is loaded and its full chart is checked
before the reader constructs a successor table. -/
namespace PhysicalPnp.TourSwitchAffinePrime
open TourSwitchMerge (Meter Table Stores)
open TourSwitchParse (Matrix)
variable {m p n : ℕ} [Fact p.Prime]

def baseRead (H : Chart m p) : List (Fin (m+1))→Meter (ZMod p × ZMod p)
  | []=>⟨(1,0),1⟩
  | i::is=>
    let tail:=baseRead H is
    ⟨(tail.value.1*H.a i,tail.value.1*H.b i+tail.value.2),tail.work+10⟩

theorem baseRead_value (H : Chart m p) (layers : List (Fin (m+1))) :
    (baseRead H layers).value=scan H (firstOnly false) layers := by
  induction layers with
  | nil=>rfl
  | cons i is ih=>simp [baseRead,scan,ih,offset,firstOnly]

theorem baseRead_work (H : Chart m p) (layers : List (Fin (m+1))) :
    (baseRead H layers).work=10*layers.length+1 := by
  induction layers with
  | nil=>rfl
  | cons i is ih=>simp only [baseRead,ih,List.length_cons]; omega

def pickReport (H : Chart m p) : Meter (Option Bool) :=
  let scanned:=baseRead H (List.finRange (m+1))
  let (a,b):=scanned.value
  ⟨if a=1 then some (decide (b=0)) else none,scanned.work+(m+1)+3⟩

theorem pick_value (H : Chart m p) : (pickReport H).value=select H := by
  simp [pickReport,baseRead_value,select,coefficients]

theorem pick_work (H : Chart m p) : (pickReport H).work=11*(m+1)+4 := by
  simp [pickReport,baseRead_work]
  omega

def clearDiagonal (A : Matrix n) := (List.finRange n).all (fun i=> !A i i)

theorem clearDiagonal_iff (A : Matrix n) : clearDiagonal A=true ↔ ∀i,A i i=false := by simp [clearDiagonal]

/-- Public inputs consist of raw adjacency bits and an indexed chart.
The row/column count and the original vertex numbers come from the chart's
address type. Shape, diagonal and every adjacency bit are verified. -/
def wordReport (bits : Word) (e : Fin n ≃ Vertex m p) (H : Chart m p) : Meter (Option (Table n)) :=
  let data:=bits.toArray
  let load:=4*data.size+6
  if data.size=n*n then
    let A:=TourSwitchParse.bytes n data
    let front:=load+12*n+6
    if clearDiagonal A then
      let chartCost:=front+32*n*n+4*n+5
      if checkChart A e H then
        let answer:=pickReport H
        ⟨answer.value.map (fun b=>TourSwitchMerge.initial (numbered e H (firstOnly b))),
          chartCost+answer.work+18*n+3⟩
      else ⟨none,chartCost⟩
    else ⟨none,front⟩
  else ⟨none,load⟩

theorem word_value (bits : Word) (e : Fin n ≃ Vertex m p) (H : Chart m p) :
    (wordReport bits e H).value=if bits.length=n*n then
      if clearDiagonal (TourSwitchParse.matrix n bits) then graphSolve (TourSwitchParse.matrix n bits) e H else none
      else none := by
  by_cases len : bits.length=n*n
  · by_cases diagonal : clearDiagonal (TourSwitchParse.bytes n bits.toArray)=true
    · by_cases good : checkChart (TourSwitchParse.bytes n bits.toArray) e H=true <;>
        simp [wordReport,graphSolve,TourSwitchParse.matrix,len,diagonal,good,pick_value]
    · simp [wordReport,TourSwitchParse.matrix,len,diagonal]
  · simp [wordReport,len]

theorem word_witness (bits : Word) (e : Fin n ≃ Vertex m p) (H : Chart m p) (v : Table n)
    (found : (wordReport bits e H).value=some v) :
    ∃q : Equiv.Perm (Fin n),Stores v q ∧ TourSwitchParse.Cover (TourSwitchParse.matrix n bits) q ∧ q.IsCycleOn Set.univ := by
  rw [word_value] at found
  split at found
  · split at found
    · exact graph_sound _ e H v found
    · contradiction
  · contradiction

theorem word_iff (bits : Word) (e : Fin n ≃ Vertex m p) (H : Chart m p) :
    (wordReport bits e H).value.isSome=true ↔ bits.length=n*n ∧
      Presents (TourSwitchParse.matrix n bits) e H ∧ (TourSwitchRawBranch.solve bits).isSome=true := by
  let A:=TourSwitchParse.matrix n bits
  rw [word_value]
  by_cases len : bits.length=n*n
  · have inferred : TourSwitchWord.side bits.length=n := len ▸ TourSwitchWord.side_square n
    have raw : (TourSwitchRawBranch.solve bits).isSome=true ↔ TourSwitchParse.Regular A ∧ TourSwitchRawBranch.Hamiltonian A := by
      rw [TourSwitchRawBranch.solve_isSome,TourSwitchRawBranch.typed,inferred,TourSwitchRawBranch.atSize_complete]
      simp [A,len]
    rw [if_pos len,raw]
    by_cases diag : clearDiagonal A=true
    · have diagonal:=(clearDiagonal_iff A).1 diag
      rw [if_pos diag,graph_complete]
      constructor
      · rintro ⟨present,tour⟩
        exact ⟨len,present,(regular_iff present).2 diagonal,tour⟩
      · exact fun h=>⟨h.2.1,h.2.2.2⟩
    · rw [if_neg diag]
      constructor
      · rintro ⟨⟩
      · rintro ⟨_,_,reg,_⟩
        exact (diag ((clearDiagonal_iff A).2 reg.diagonal)).elim
  · simp [len]

theorem word_work (bits : Word) (e : Fin n ≃ Vertex m p) (H : Chart m p) :
    (wordReport bits e H).work≤4*bits.length+32*n^2+34*n+11*(m+1)+24 := by
  unfold wordReport
  simp only [List.size_toArray]
  split
  · split
    · split <;> dsimp only <;> try rw [pick_work]
      all_goals nlinarith
    · dsimp only
      nlinarith
  · dsimp only
    nlinarith

end PhysicalPnp.TourSwitchAffinePrime
