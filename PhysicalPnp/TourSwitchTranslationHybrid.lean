import PhysicalPnp.TourSwitchTranslationPolynomial
import PhysicalPnp.TourSwitchTranslationResult
import PhysicalPnp.TourSwitchHybridWork

/-! The signed-layer solver is a checked first pass for the full two-regular
Hamiltonian language. A chart NO excludes every Hamiltonian cycle. A chart
tour receives the ordinary whole-file regularity and successor check. Files
with no recognized chart take the existing general search. -/
namespace PhysicalPnp.TourSwitchTranslationHybrid

open TourSwitchBasis (Meter)
open TourSwitchParse (Regular matrix)
open TourSwitchRawBranch (Hamiltonian verify)
open TourSwitchTranslation (read rawReport rawReport_value)
open TourSwitchWord (side)

def Yes (w : Word) : Prop := ∃v,w.length=v*v ∧ Regular (matrix v w) ∧ Hamiltonian (matrix v w)

theorem yes_iff (w : Word) : Yes w ↔ w.length=(side w.length)*(side w.length) ∧
    Regular (matrix (side w.length) w) ∧ TourSwitchTranslation.RawTour w := by
  constructor
  · rintro ⟨v,shape,reg,tour⟩
    have eq : side w.length=v := shape ▸ TourSwitchWord.side_square v
    unfold TourSwitchTranslation.RawTour
    rw [eq]
    exact ⟨shape,reg,tour⟩
  · exact fun h=>⟨_,h⟩

/-- If the chart found a tour, full-file verification can still reject it
when the source is outside the two-regular degree or shape conditions. -/
theorem chart_verifies_iff (w : Word) (out : List ℕ) (hit : read w=some (some out)) :
    verify w out=true ↔ Yes w := by
  have witness : TourSwitchTranslation.RawWitness w out := TourSwitchTranslation.read_sound w _ hit
  rw [TourSwitchRawBranch.verify_iff,yes_iff]
  constructor
  · rintro ⟨shape,reg,p,_,cover,tour⟩
    exact ⟨shape,reg,p,cover,tour⟩
  · rintro ⟨shape,reg,_⟩
    exact ⟨shape,reg,witness⟩

/-- The verification ledger uses raw length to bound the matrix side and
charges separately for the extra length traversal on the chart-YES branch.
No fallback search is run on either recognized outcome. -/
def reportWith (hint : Option (List ℕ)) (w : Word) : Meter (Option (List ℕ)) :=
  let first := rawReport w
  match first.value with
  | none =>
    let job := TourSwitchHybrid.reportWith hint w
    ⟨job.value,first.work+job.work+3⟩
  | some none => ⟨none,first.work+3⟩
  | some (some out) =>
    let L := w.length
    ⟨if verify w out then some out else none,
      first.work+TourSwitchFrontier.verifyCost L L+2*L+7⟩

def report (w : Word) := reportWith none w
def solveWith (hint : Option (List ℕ)) (w : Word) := (reportWith hint w).value
def solve (w : Word) := (report w).value

theorem outside (hint : Option (List ℕ)) (w : Word) (miss : read w=none) :
    solveWith hint w=TourSwitchHybrid.solveWith hint w ∧
    (reportWith hint w).work=(rawReport w).work+(TourSwitchHybrid.reportWith hint w).work+3 := by
  simp [solveWith,reportWith,rawReport_value,miss,TourSwitchHybrid.solveWith]

theorem chart_no (hint : Option (List ℕ)) (w : Word) (hit : read w=some none) :
    solveWith hint w=none ∧ (reportWith hint w).work=(rawReport w).work+3 := by
  simp [solveWith,reportWith,rawReport_value,hit]

theorem chart_yes (hint : Option (List ℕ)) (w : Word) (out : List ℕ) (hit : read w=some (some out)) :
    solveWith hint w=(if verify w out then some out else none) ∧
    (reportWith hint w).work=(rawReport w).work+TourSwitchFrontier.verifyCost w.length w.length+2*w.length+7 := by
  simp [solveWith,reportWith,rawReport_value,hit]

theorem completeWith (hint : Option (List ℕ)) (w : Word) : (solveWith hint w).isSome=true ↔ Yes w := by
  cases h : read w with
  | none => rw [(outside hint w h).1]; exact TourSwitchHybrid.solveWith_complete hint w
  | some result =>
    cases result with
    | none =>
      have no : ¬TourSwitchTranslation.RawTour w := TourSwitchTranslation.read_sound w _ h
      rw [(chart_no hint w h).1]
      exact ⟨fun bad=>by contradiction,fun yes=>False.elim (no ((yes_iff w).1 yes).2.2)⟩
    | some out =>
      have law:=chart_verifies_iff w out h
      rw [(chart_yes hint w out h).1,←law]
      cases verify w out <;> simp

theorem complete (w : Word) : (solve w).isSome=true ↔
    ∃v,w.length=v*v ∧ Regular (matrix v w) ∧ Hamiltonian (matrix v w) := completeWith none w

theorem verifiedWith (hint : Option (List ℕ)) (w : Word) (out : List ℕ) (hit : solveWith hint w=some out) :
    verify w out=true := by
  cases h : read w with
  | none =>
    rw [(outside hint w h).1,TourSwitchHybrid.solveWith_eq] at hit
    exact TourSwitchHybrid.candidate_verified _ _ _ hit
  | some result =>
    cases result with
    | none => rw [(chart_no hint w h).1] at hit; contradiction
    | some candidate =>
      rw [(chart_yes hint w candidate h).1] at hit
      cases verdict : verify w candidate <;> simp [verdict] at hit
      exact hit ▸ verdict

theorem verified (w : Word) (out : List ℕ) (hit : solve w=some out) : verify w out=true :=
  verifiedWith none w out hit

theorem output_spec (w : Word) (out : List ℕ) (hit : solve w=some out) :
    ∃p : Equiv.Perm (Fin (side w.length)), out=List.ofFn (fun i=>(p i).val) ∧
      TourSwitchParse.Cover (matrix (side w.length) w) p ∧ p.IsCycleOn Set.univ :=
  ((TourSwitchRawBranch.verify_iff w out).1 (verified w out hit)).2.2

private theorem verify_bound (L : ℕ) :
    TourSwitchFrontier.verifyCost L L + 2*L + 7 ≤ 300*(L+1)^3 := by
  unfold TourSwitchFrontier.verifyCost TourSwitchRawBranch.sideAllowance
  nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)]

theorem recognized_work (hint : Option (List ℕ)) (w : Word) (found : (read w).isSome=true) :
    (reportWith hint w).work ≤ 2800*(w.length+1)^3 := by
  have prep := TourSwitchTranslation.raw_polynomial w
  obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp found
  cases r with
  | none =>
    rw [(chart_no hint w hit).2]
    have pos : 0<(w.length+1)^3 := by positivity
    omega
  | some out =>
    rw [(chart_yes hint w out hit).2]
    have price := verify_bound w.length
    omega

/-- The unrestricted bound compares two actual metered runs on the same
word and supplied order. Recognition gives a separate cubic bound. -/
theorem work_additive (hint : Option (List ℕ)) (w : Word) :
    (reportWith hint w).work ≤ (TourSwitchHybrid.reportWith hint w).work + 2800*(w.length+1)^3 := by
  cases h : read w with
  | none =>
    rw [(outside hint w h).2]
    have prep := TourSwitchTranslation.raw_polynomial w
    have pos : 0<(w.length+1)^3 := by positivity
    omega
  | some r =>
    exact (recognized_work hint w (Option.isSome_iff_exists.mpr ⟨r,h⟩)).trans (Nat.le_add_left ..)

theorem linked_work (hint : Option (List ℕ)) (cs : Fin (b+1)→TourSwitchTranslation.Layer s)
    (good : ∀i,TourSwitchTranslation.linked (cs i)=true) :
    (reportWith hint (TourSwitchTranslation.word cs)).work ≤ 2800*((TourSwitchTranslation.word cs).length+1)^3 :=
  recognized_work hint _ (TourSwitchTranslation.read_complete cs good)

theorem matched_work (hint : Option (List ℕ)) (m : ℕ) (yes : Bool) :
    (reportWith hint (TourSwitchTranslation.word (TourSwitchTranslation.matched m yes))).work ≤
      2800*((2*m+3)^4+1)^3 := by
  simpa only [TourSwitchTranslation.matched_length] using linked_work hint _ (TourSwitchTranslation.matched_linked m yes)

end PhysicalPnp.TourSwitchTranslationHybrid
