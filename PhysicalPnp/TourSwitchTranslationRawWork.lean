import PhysicalPnp.TourSwitchTranslationRaw
import PhysicalPnp.TourSwitchRawBranchWork

/-! A whole-file indexed ledger for searching dimensions as well as
offsets. It shares one input array. Each of the two candidate orientations
and both public offset indices is tried per layer. The charge includes
candidate construction, raw cell addressing, testing the relative switch,
building the recovered table, running the residue solver and serializing
the original destination numbers. -/
namespace PhysicalPnp.TourSwitchTranslation

open TourSwitchBasis (Meter)

theorem raw_cell_trials (b s : ℕ) : ((b+1)*(candidates s).length)*((s+1)*size b s)
    = 2*(s+1)^2*(size b s)^2 := by rw [candidate_count]; unfold size; ring

theorem lanes_le (b s : ℕ) : s+1 ≤ size b s := Nat.le_mul_of_pos_left _ (by omega)
theorem layers_le (b s : ℕ) : b+1 ≤ size b s := Nat.le_mul_of_pos_right _ (by omega)

/-- An allowance of 128 indexed operations per potential quadruple covers
the two cell tests, list and vector allocations, modular arithmetic and
the inverse test. The exact cell-test count is in `raw_cell_trials`. -/
def chartCost (v : ℕ) := 128*(v+1)^4

theorem chart_trials_le (b s : ℕ) :
    ((b+1)*(candidates s).length)*((s+1)*size b s) ≤ 2*(size b s)^4 := by
  rw [raw_cell_trials,show (size b s)^4=(size b s)^2*(size b s)^2 by ring]
  rw [←Nat.mul_assoc]
  gcongr
  exact lanes_le b s

def shapeReport (data : Array Bool) (b s : ℕ) : Meter (Option (Option (List ℕ))) :=
  let v := size b s
  if data.size≠v*v then ⟨none,8⟩ else
    let A := TourSwitchParse.bytes v data
    match discover (board b s A) with
    | none => ⟨none,chartCost v+10⟩
    | some cs =>
      let job := report (List.ofFn cs.get)
      ⟨some (job.value.map (output cs)),chartCost v+job.work+64*(v+1)+12⟩

theorem shapeReport_value (data : Array Bool) (b s : ℕ) :
    (shapeReport data b s).value=atShape data b s := by
  unfold shapeReport atShape
  dsimp only
  by_cases h : data.size≠size b s*size b s
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]
    cases discover (board b s (TourSwitchParse.bytes (size b s) data)) <;> rfl

def shapeBudget (v : ℕ) := chartCost v+solveBudget v v+64*(v+1)+12

theorem shapeReport_work (data : Array Bool) (b s : ℕ) :
    (shapeReport data b s).work≤shapeBudget (size b s) := by
  let v:=size b s
  unfold shapeReport
  dsimp only
  split
  · change 8≤chartCost v+solveBudget v v+64*(v+1)+12; omega
  · cases h : discover (board b s (TourSwitchParse.bytes (size b s) data)) with
    | none => change chartCost v+10≤chartCost v+solveBudget v v+64*(v+1)+12; omega
    | some cs =>
      have e := report_work (List.ofFn cs.get)
      rw [List.length_ofFn] at e
      have widen : solveBudget (s+1) (b+1) ≤ solveBudget v v := by
        unfold solveBudget; gcongr
        all_goals first | exact lanes_le b s | exact layers_le b s
      change chartCost v+_+64*(v+1)+12≤chartCost v+solveBudget v v+64*(v+1)+12
      omega

private theorem budget_mono {v t : ℕ} (h : v≤t) : shapeBudget v≤shapeBudget t := by
  unfold shapeBudget chartCost solveBudget; gcongr

def scanReport (data : Array Bool) (v : ℕ) : List ℕ → Meter (Option (Option (List ℕ)))
  | [] => ⟨none,1⟩
  | b::bs =>
    let p := shapeReport data b (v/(b+1)-1)
    match p.value with
    | some r => ⟨some r,p.work+10⟩
    | none =>
      let rest := scanReport data v bs
      ⟨rest.value,p.work+rest.work+10⟩

theorem scanReport_value (data : Array Bool) (v : ℕ) (bs : List ℕ) :
    (scanReport data v bs).value=scan data v bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold scanReport scan
    dsimp only
    rw [shapeReport_value]
    cases atShape data b (v/(b+1)-1) <;> simp [ih]

theorem scanReport_work (data : Array Bool) (v : ℕ) (bs : List ℕ) (fit : ∀k∈bs,k<v) :
    (scanReport data v bs).work ≤ (bs.length+1)*(shapeBudget v+10) := by
  induction bs with
  | nil => change 1≤(0+1)*(shapeBudget v+10); omega
  | cons k bs ih =>
    have hk : k+1≤v := fit _ List.mem_cons_self
    have positive : 0<v/(k+1) := Nat.div_pos hk (by omega)
    have bounded : size k (v/(k+1)-1)≤v := by
      unfold size
      rw [Nat.sub_add_cancel positive,Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have pay := (shapeReport_work data k (v/(k+1)-1)).trans (budget_mono bounded)
    have tail := ih (fun j hj=>fit j (List.mem_cons_of_mem _ hj))
    unfold scanReport
    dsimp only
    cases (shapeReport data k (v/(k+1)-1)).value with
    | none =>
      change _+_+10 ≤ (bs.length+1+1)*(shapeBudget v+10)
      rw [Nat.succ_mul]
      omega
    | some r =>
      change _+10 ≤ (bs.length+1+1)*(shapeBudget v+10)
      rw [Nat.succ_mul]
      omega

def rawReport (w : Word) : Meter (Option (Option (List ℕ))) :=
  let data := w.toArray
  let v := TourSwitchWord.side data.size
  let result := scanReport data v (List.range v)
  ⟨result.value,5*data.size+TourSwitchRawBranch.sideAllowance data.size+4*(v+1)+result.work+6⟩

theorem rawReport_value (w : Word) : (rawReport w).value=read w := scanReport_value _ _ _

def rawBudget (len v : ℕ) :=
  5*len+TourSwitchRawBranch.sideAllowance len+4*(v+1)+(v+1)*(shapeBudget v+10)+6

theorem rawReport_work (w : Word) :
    (rawReport w).work ≤ rawBudget w.length (TourSwitchWord.side w.length) := by
  let v:=TourSwitchWord.side w.length
  have core := scanReport_work w.toArray v (List.range v) (fun _ h=>List.mem_range.mp h)
  rw [List.length_range] at core
  unfold rawReport rawBudget
  simp only [List.size_toArray]
  exact Nat.add_le_add_right (Nat.add_le_add_left core _) 6

end PhysicalPnp.TourSwitchTranslation
