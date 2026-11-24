import PhysicalPnp.TourSwitchRingAffineRaw

/-! Count the searches from each raw destination to its index in the next
layer. The dense tables are constructed once and are passed directly to
the affine solver. One indexed operation reads or writes a scalar, tests
an equality, or performs one modular arithmetic operation. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchTranslation (Lane)
open TourSwitchMerge (Meter Table)

def findTarget (dst : Vector (Fin n) (s+1)) (v : Fin n) : List (Lane s) → Meter (Option (Lane s))
  | [] => ⟨none,1⟩
  | i::is =>
    if dst.get i == v then ⟨some i,5⟩ else
      let tail := findTarget dst v is
      ⟨tail.value,tail.work+5⟩

theorem findTarget_value (dst : Vector (Fin n) (s+1)) (v : Fin n) (is : List (Lane s)) :
    (findTarget dst v is).value=is.find? (fun i=>dst.get i == v) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases h : dst.get i == v <;> simp [findTarget,List.find?,h,ih]

theorem findTarget_work (dst : Vector (Fin n) (s+1)) (v : Fin n) (is : List (Lane s)) :
    (findTarget dst v is).work≤5*is.length+1 := by
  induction is with
  | nil => exact Nat.le_refl 1
  | cons i is ih =>
    cases h : dst.get i == v <;> simp only [findTarget,h,Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

private theorem getFn (f : Fin k→α) (i : Fin k) : (Vector.ofFn f).get i=f i := by simp [Vector.get]

def rowReport (o : Layout n) (r t : Fin n) (s : ℕ) (f : Bool) : Meter (Table (s+1)) :=
  let src := laneVector o r s
  let dst := laneVector o t s
  let labels := List.finRange (s+1)
  let runs := Vector.ofFn fun a => findTarget dst (o.arrow f (src.get a)) labels
  ⟨runs.map (fun h=>h.value.getD 0), (∑ a, (runs.get a).work) + 40*(s+2)⟩

theorem rowReport_value (o : Layout n) (r t : Fin n) (s : ℕ) (f : Bool) :
    (rowReport o r t s f).value=tables o r t s f := by
  apply Vector.ext
  intro i hi
  simp only [rowReport,tables,Vector.getElem_map,Vector.getElem_ofFn,findTarget_value,lookup]

theorem rowReport_work (o : Layout n) (r t : Fin n) (s : ℕ) (f : Bool) :
    (rowReport o r t s f).work≤50*(s+2)^2 := by
  have entry (a : Lane s) := findTarget_work (laneVector o t s) (o.arrow f ((laneVector o r s).get a))
    (List.finRange (s+1))
  simp only [List.length_finRange] at entry
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => entry a)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  simp only [rowReport,getFn]
  change (∑ a : Lane s, (findTarget _ (o.arrow f ((laneVector o r s).get a)) _).work) + _≤_
  nlinarith [Nat.zero_le (s^2)]

def assembleReport (o : Layout n) (rs : Vector (Fin n) (b+1)) (s : ℕ) :
    Meter (Vector (Table (s+1) × Table (s+1)) (b+1)) :=
  let rows := Vector.ofFn fun i =>
    let r := rs.get i
    let t := rs.get (finRotate _ i)
    (rowReport o r t s false,rowReport o r t s true)
  ⟨rows.map (fun p => (p.1.value,p.2.value)),(∑i,((rows.get i).1.work+(rows.get i).2.work))+18*(b+2)⟩

theorem assembleReport_value (o : Layout n) (rs : Vector (Fin n) (b+1)) (s : ℕ) :
    (assembleReport o rs s).value=assemble o rs s := by
  apply Vector.ext
  intro i hi
  simp only [assembleReport,assemble,Vector.getElem_map,Vector.getElem_ofFn,rowReport_value]

theorem assembleReport_work (o : Layout n) (rs : Vector (Fin n) (b+1)) (s : ℕ) :
    (assembleReport o rs s).work ≤ 120*(b+2)*(s+2)^2 := by
  let run (i : Fin (b+1)) f := rowReport o (rs.get i) (rs.get (finRotate _ i)) s f
  have cell (i : Fin (b+1)) : (run i false).work+(run i true).work≤100*(s+2)^2 := by
    change (rowReport ..).work+_≤_
    have h := Nat.add_le_add (rowReport_work o (rs.get i) (rs.get (finRotate _ i)) s false)
      (rowReport_work o (rs.get i) (rs.get (finRotate _ i)) s true)
    dsimp [run]
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cell i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  simp only [assembleReport,getFn]
  change (∑i,((run i false).work+(run i true).work))+_≤_
  nlinarith [Nat.zero_le (b*s^2),Nat.zero_le (b*s),Nat.zero_le (s^2)]

end PhysicalPnp.TourSwitchRingDiscovery
