import PhysicalPnp.TourSwitchRingAffineTablesWork
import PhysicalPnp.TourSwitchFrontierReaderWork

/-! Indexed accounting for all raw inputs, including malformed files.
The reader stops at the first successful rotation. Failed fits skip the
arithmetic solver and failed searches skip the final full-file check. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchMerge (Meter)
open TourSwitchTranslationExceptional (Witness)
open TourSwitchWord (side)
open private scan_from from PhysicalPnp.TourSwitchTranslationExceptional

private theorem flag_count (ts : PairTables s) (cs : List (TourSwitchAffineUnits.Layer s)) (w : Witness)
    (got : TourSwitchAffineUnits.solve ts cs=some w) : w.2.length=cs.length := by
  let normal := TourSwitchAffineUnits.compile cs
  let rows := normal.rows
  let a f := TourSwitchAffineUnits.scaleTable normal.scale (ts f)
  change (TourSwitchTranslationExceptional.scan (a false,a true) (TourSwitchTranslation.tableReport rows).value
    (TourSwitchTranslationExceptional.tickets s)).value=some w at got
  rw [TourSwitchTranslation.tableReport_value] at got
  obtain ⟨q,_,hit⟩ := scan_from _ _ _ _ got
  unfold TourSwitchTranslationExceptional.trial at hit
  cases h : (TourSwitchTranslation.table rows).get q.2 with
  | none => simp [h] at hit
  | some fs =>
    rw [h] at hit
    dsimp only at hit
    split at hit
    · cases hit
      exact (TourSwitchTranslation.stored rows _ fs h).length_eq.trans (TourSwitchAffineUnits.length cs)
    · contradiction

/-- At every tested suffix layer: one scan for an inverse, two complete
table checks, three calibration lookups, and construction of the layer
record and vectors. Charge the full scans even on the short-circuit path. -/
def fitCost (b s : ℕ) := 64*(b+1)*(s+2)

def backendReport (t : Bank b s) : Meter (Option Witness) :=
  match fitAll t with
  | none => ⟨none,fitCost b s+2⟩
  | some cs =>
    let job := TourSwitchAffineUnits.report (t 0) (List.ofFn cs.get)
    ⟨job.value,fitCost b s+job.work+5⟩

theorem backendReport_value (t : Bank b s) : (backendReport t).value=backend t := by
  cases h : fitAll t <;> simp [backendReport,backend,TourSwitchAffineUnits.solve,h]

theorem backendReport_work (t : Bank b s) :
    (backendReport t).work ≤ fitCost b s+66*(s+1)*(b+1)+180*(s+2)^3+5 := by
  cases h : fitAll t with
  | none => simp only [backendReport,h]; omega
  | some cs =>
    have bound := TourSwitchAffineUnits.indexed_work (t 0) (List.ofFn cs.get)
    simp only [List.length_ofFn] at bound
    simp only [backendReport,h]
    omega

theorem backendReport_flags (t : Bank b s) (wit : Witness) (hit : (backendReport t).value=some wit) :
    wit.2.length=b := by
  rw [backendReport_value] at hit
  obtain ⟨cs,_,yes⟩ := Option.bind_eq_some.mp hit
  exact (flag_count (t 0) (List.ofFn cs.get) wit yes).trans List.length_ofFn

/-- Each of the v possible owner names scans the public root list once.
Write v original destinations and materialize the returned flag list. -/
def writeCost (v b flags : ℕ) := 16*(v+1)*(b+2)+8*(flags+2)

/-- The metadata allowance covers two table walks per root step, the scan
counting the members of a root, and conversions between vectors and lists. -/
def metadata (v b : ℕ) := 24*(v+b+3)

def checkedTrial (w : Word) (o : Layout n) (r : Fin n) (b s : ℕ) : Meter (Option (List ℕ)) :=
  let rs := rootVector o r b
  let cells := assembleReport o rs s
  let run := backendReport (asBank cells.value)
  let before := metadata n b+cells.work+run.work
  match run.value with
  | none => ⟨none,before+2⟩
  | some wit =>
    let out := output o rs wit
    ⟨(some out).filter (TourSwitchRawBranch.verify w),
     before+writeCost n b wit.2.length+TourSwitchFrontier.verifyCost w.length (side w.length)+5⟩

theorem checkedTrial_value (w : Word) (o : Layout n) (r : Fin n) (b s : ℕ) :
    (checkedTrial w o r b s).value=trial w o r b s := by
  unfold checkedTrial trial
  dsimp only
  rw [backendReport_value,assembleReport_value]
  cases backend _ <;> rfl

def trialCost (len v b s : ℕ) := metadata v b+120*(b+2)*(s+2)^2+fitCost b s+
  66*(s+1)*(b+1)+180*(s+2)^3+writeCost v b b+TourSwitchFrontier.verifyCost len (side len)+12

theorem checkedTrial_work (w : Word) (o : Layout n) (r : Fin n) (b s : ℕ) :
    (checkedTrial w o r b s).work ≤ trialCost w.length n b s := by
  let rs := rootVector o r b
  let cells := assembleReport o rs s
  let job := backendReport (asBank cells.value)
  have one := assembleReport_work o rs s
  have two := backendReport_work (asBank cells.value)
  change cells.work ≤ _ at one
  change job.work ≤ _ at two
  unfold checkedTrial
  change (match job.value with
    | none => (⟨none,metadata n b+cells.work+job.work+2⟩ : Meter (Option (List ℕ)))
    | some wit => ⟨_,metadata n b+cells.work+job.work+writeCost n b wit.2.length+
        TourSwitchFrontier.verifyCost w.length (side w.length)+5⟩).work ≤ _
  cases hit : job.value with
  | none => dsimp only; unfold trialCost; omega
  | some wit =>
    have len := backendReport_flags (asBank cells.value) wit hit
    dsimp only
    rw [len]
    unfold trialCost
    omega

def scanRoots (w : Word) (o : Layout n) (b : ℕ) : List (Fin n) → Meter (Option (List ℕ))
  | [] => ⟨none,1⟩
  | r::rs =>
    let run := checkedTrial w o r b ((o.members r).card-1)
    match run.value with
    | some out => ⟨some out,run.work+4⟩
    | none => let tail := scanRoots w o b rs; ⟨tail.value,run.work+tail.work+5⟩

theorem scanRoots_value (w : Word) (o : Layout n) (b : ℕ) (rs : List (Fin n)) :
    (scanRoots w o b rs).value=rs.findSome? (fun r=>trial w o r b ((o.members r).card-1)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : trial w o r b ((o.members r).card-1) <;> simp [scanRoots,checkedTrial_value,List.findSome?,h,ih]

private theorem trialCost_mono (len v b s : ℕ) (hb : b≤v) (hs : s≤v) :
    trialCost len v b s≤trialCost len v v v := by
  unfold trialCost metadata fitCost writeCost
  gcongr

theorem scanRoots_work (w : Word) (o : Layout n) (b : ℕ) (hb : b≤n) (rs : List (Fin n)) :
    (scanRoots w o b rs).work ≤ rs.length*(trialCost w.length n n n+5)+1 := by
  induction rs with
  | nil => simp only [scanRoots,List.length_nil,zero_mul,zero_add,le_refl]
  | cons r rs ih =>
    have card : (o.members r).card≤n := by simpa only [Fintype.card_fin] using Finset.card_le_univ (o.members r)
    have bound := (checkedTrial_work w o r b ((o.members r).card-1)).trans
      (trialCost_mono w.length n b _ hb (by omega))
    simp only [List.length_cons,Nat.add_mul,one_mul]
    unfold scanRoots
    dsimp only
    cases (checkedTrial w o r b ((o.members r).card-1)).value <;> dsimp only <;> omega

def solveReport (w : Word) : Meter (Option (List ℕ)) :=
  let front := report w
  match front.value with
  | none => ⟨none,front.steps+2⟩
  | some o =>
    let run := scanRoots w o (o.layers.length-1) o.layers
    ⟨run.value,front.steps+run.work+4*o.layers.length+6⟩

theorem solveReport_value (w : Word) : (solveReport w).value=solve w := by
  unfold solveReport solve
  change (match read w with
    | none => (⟨none,(report w).steps+2⟩ : Meter (Option (List ℕ)))
    | some o => ⟨_,_⟩).value=_
  cases h : read w <;> simp [scanRoots_value,searchLayout]

private theorem entire_trial (w : Word) :
    trialCost w.length (side w.length) (side w.length) (side w.length) ≤ 3600*(w.length+1)^3 := by
  let L := w.length
  let v := side L
  have h : v≤L := TourSwitchWord.side_le L
  unfold trialCost metadata fitCost writeCost TourSwitchFrontier.verifyCost TourSwitchRawBranch.sideAllowance
  change 24*(v+v+3)+120*(v+2)*(v+2)^2+64*(v+1)*(v+2)+66*(v+1)*(v+1)+180*(v+2)^3+
    (16*(v+1)*(v+2)+8*(v+2))+(8*(L+1)+8*(L+1)+256*(v+1)^3)+12 ≤ _
  calc
    _ ≤ 24*(L+L+3)+120*(L+2)*(L+2)^2+64*(L+1)*(L+2)+66*(L+1)*(L+1)+180*(L+2)^3+
        (16*(L+1)*(L+2)+8*(L+2))+(8*(L+1)+8*(L+1)+256*(L+1)^3)+12 := by gcongr
    _ ≤ 3600*(L+1)^3 := by nlinarith [Nat.zero_le (L^3),Nat.zero_le (L^2)]

/-- The bound holds even off the promise and charges the full input parse
plus every rotation actually tried, using only the indexed operation model. -/
theorem solveReport_work (w : Word) : (solveReport w).work ≤ 5200*(w.length+1)^4 := by
  have front := report_steps w
  have each := entire_trial w
  have cube : (w.length+1)^3≤(w.length+1)^4 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have pos : 0<(w.length+1)^4 := by positivity
  unfold solveReport
  dsimp only
  cases hit : (report w).value with
  | none => dsimp only; omega
  | some o =>
    obtain ⟨_,_,_,cert⟩ := read_sound w o hit
    have len : o.layers.length≤side w.length := by simpa only [Fintype.card_fin] using cert.distinct.length_le_card
    have run := scanRoots_work w o _ (Nat.le_trans (Nat.sub_le _ 1) len) o.layers
    have mul := Nat.mul_le_mul (len.trans (TourSwitchWord.side_le _)) (Nat.add_le_add_right each 5)
    simp only
    nlinarith [Nat.zero_le (w.length^2),Nat.zero_le (w.length^3),Nat.zero_le (w.length^4)]

private theorem vertices_work (w : Word) :
    (solveReport w).work ≤ 20*(side w.length+1)*(w.length+1)+5200*(side w.length+1)^4 := by
  let L := w.length
  let v := side L
  have before : (report w).steps≤12*(L+1)+1500*(v+1)^3+14 := by
    have raw := at_steps v w
    change 8*(L+1)+(reportAt v w).steps+2≤_
    omega
  have each : trialCost L v v v ≤ 16*(L+1)+3600*(v+1)^3 := by
    unfold trialCost metadata fitCost writeCost TourSwitchFrontier.verifyCost TourSwitchRawBranch.sideAllowance
    change 24*(v+v+3)+120*(v+2)*(v+2)^2+64*(v+1)*(v+2)+66*(v+1)*(v+1)+180*(v+2)^3+
      (16*(v+1)*(v+2)+8*(v+2))+(8*(L+1)+8*(L+1)+256*(v+1)^3)+12 ≤ _
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3)]
  change (solveReport w).work ≤ 20*(v+1)*(L+1)+5200*(v+1)^4
  unfold solveReport
  dsimp only
  cases hit : (report w).value with
  | none =>
    dsimp only
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3),Nat.zero_le (v^4),Nat.zero_le (v*L)]
  | some o =>
    obtain ⟨_,_,_,ok⟩ := read_sound w o hit
    have len : o.layers.length≤v := by simpa only [Fintype.card_fin] using ok.distinct.length_le_card
    have run := scanRoots_work w o _ (Nat.le_trans (Nat.sub_le _ 1) len) o.layers
    have mul := Nat.mul_le_mul len (Nat.add_le_add_right each 5)
    have sum := run.trans (Nat.add_le_add_right mul 1)
    dsimp only
    nlinarith [Nat.zero_le (v^2),Nat.zero_le (v^3),Nat.zero_le (v^4),Nat.zero_le (v*L)]

/-- A nonsquare has inferred dimension zero. On a square, bounding the
fourth power of its side by the square of its bit length tightens the
all-input ledger to quadratic raw-length work. -/
theorem quadratic_work (w : Word) : (solveReport w).work ≤ 20820*(w.length+1)^2 := by
  let L := w.length
  let v := side L
  have squareBound : v^2≤L := by
    change ((TourSwitchWord.square L).getD 0)^2≤L
    cases h : TourSwitchWord.square L with
    | none => exact Nat.zero_le L
    | some z => simpa only [Option.getD_some,pow_two] using ((TourSwitchWord.square_iff L z).mp h).le
  have plus : (v+1)^2≤2*(L+1) := by
    have basic (t : ℕ) : (t+1)^2≤2*(t^2+1) := by
      cases t with
      | zero => decide
      | succ t => nlinarith [Nat.zero_le (t^2)]
    exact (basic v).trans (Nat.mul_le_mul_left 2 (Nat.succ_le_succ squareBound))
  have fourth : (v+1)^4 ≤ 4*(L+1)^2 := by
    calc
      (v+1)^4 = ((v+1)^2)^2 := by ring
      _ ≤ (2*(L+1))^2 := Nat.pow_le_pow_left plus _
      _ = _ := by ring
  have product : (v+1)*(L+1)≤(L+1)^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (TourSwitchWord.side_le L))
  have full := vertices_work w
  change (solveReport w).work ≤ 20*(v+1)*(L+1)+5200*(v+1)^4 at full
  change (solveReport w).work ≤ 20820*(L+1)^2
  nlinarith only [full,fourth,product]

end PhysicalPnp.TourSwitchRingDiscovery
