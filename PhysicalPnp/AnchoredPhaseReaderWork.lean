import PhysicalPnp.AnchoredPhaseReaderPasses
import PhysicalPnp.ClausePairBlindRestrictionRaw

/-! Polynomial indexed work of the full public decision and witness reader.
All candidate phases are taken from the decoded literal occurrences. -/
namespace PhysicalPnp.AnchoredPhaseReader.Work
open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open ClausePairBlindRestriction (restrict)
variable [DecidableEq α]

def finish (F : CNF α) (ps : List (Lit α)) (H : CNF α) : Meter (Result α) :=
  let flat := joined H
  let pinned := positives ps
  let free := positives flat.value
  let a := pinned.value ++ free.value
  let ok := verify a F
  ⟨if ok.value then .yes a else .unknown,flat.work+pinned.work+free.work+2*pinned.value.length+ok.work+3⟩

omit [DecidableEq α] in
private theorem pos_le (ls : List (Lit α)) : (trueNames ls).length≤ls.length := List.length_filterMap_le ..

theorem finish_bound (F : CNF α) (ps : List (Lit α)) (H : CNF α) (r : LocalCNF.records F≤L)
    (p : ps.length≤L) (s : LocalCNF.records H≤L) : (finish F ps H).work≤35*(L+1)^3 := by
  have z := sizes H s
  have pin := collect_work (fun l : Lit α => ⟨if l.2 then some l.1 else none,2⟩) ps 2 (fun _ _=>le_rfl)
  have free := collect_work (fun l : Lit α => ⟨if l.2 then some l.1 else none,2⟩) H.flatten 2 (fun _ _=>le_rfl)
  change (positives ps).work≤_ at pin
  change (positives H.flatten).work≤_ at free
  have fit1 := pos_le ps
  have fit2 := pos_le H.flatten
  have fit := verify_work (trueNames ps++trueNames H.flatten) F r (by simp only [List.length_append]; omega)
  have flat := z.2.1
  simp only [finish,joined_value,pos_value,joined_work]
  ring_nf at *; omega

def basicMeter (F : CNF α) : Meter (Result α) :=
  let pins := unitList F
  let clash := anyM (fun l=>member (opposite l) pins.value) pins.value
  let fee := pins.work+clash.work+2
  if clash.value then ⟨.no,fee⟩ else
    let rows := collect (keepRow pins.value) F
    let empty := member ([] : CNF.Clause α) rows.value
    let setup := fee+rows.work+empty.work+2
    if empty.value then ⟨.no,setup⟩ else
      let endStep := finish F pins.value rows.value
      ⟨endStep.value,setup+endStep.work+1⟩

private theorem conflict_value (ps : List (Lit α)) : (anyM (fun l=>member (opposite l) ps) ps).value=Clash ps := by
  apply Bool.eq_iff_iff.mpr; simp [any_value,member_value,clash_iff,List.any_eq_true]

private theorem rows_value (F : CNF α) : (collect (keepRow (singles F)) F).value=reduce F := by
  simp only [collect_value,keep_value]; rfl

private theorem basic_eq (F : CNF α) : basic F=
    if Clash (singles F) then .no else if (reduce F).contains [] then .no else
    if F.eval (assignment (candidate F)) then .yes (candidate F) else .unknown := rfl

theorem basic_value (F : CNF α) : (basicMeter F).value=basic F := by
  have empty : (member ([] : CNF.Clause α) (reduce F)).value=(reduce F).contains [] := by
    apply Bool.eq_iff_iff.mpr; simp [member_value]
  simp only [basicMeter,unit_value,conflict_value,rows_value,empty,basic_eq,finish,joined_value,pos_value,verify_value]
  cases a : Clash (singles F) <;> cases b : (reduce F).contains [] <;> rfl

theorem basic_work (F : CNF α) (r : LocalCNF.records F≤L) : (basicMeter F).work≤60*(L+1)^3 := by
  have dims := sizes F r
  have pins : (singles F).length≤L := (List.length_filterMap_le _ _).trans dims.1
  have rawUnits := collect_work (fun c : CNF.Clause α=> ⟨match c with | [l]=>some l | _=>none,3⟩) F 3 (fun _ _=>le_rfl)
  change (unitList F).work≤_ at rawUnits
  have conflict := any_work (fun l=>member (opposite l) (singles F)) (singles F) (1+L*3)
    (fun l _ => (member_work ..).trans (by omega))
  have conflictMax := Nat.mul_le_mul_right ((1+L*3)+2) pins
  have rows := collect_work (keepRow (singles F)) F (10*(L+1)^2) (fun c hc=>keep_work _ _ L pins (dims.2.2 c hc))
  have rowsMax := Nat.mul_le_mul_right (10*(L+1)^2+2) dims.1
  have small := (reduce_records F).trans r
  have empty := member_work ([] : CNF.Clause α) (reduce F)
  have smallCount := (sizes _ small).1
  have endStep := finish_bound F _ _ r pins small
  simp only [basicMeter,unit_value,rows_value]
  have n:=dims.1
  split <;> (try split) <;> dsimp only <;> ring_nf at * <;> omega

private theorem yes_size (F : CNF α) (a : List α) (hit : basic F=.yes a) (r : LocalCNF.records F≤L) :
    a.length≤2*L := by
  have id : a=candidate F := by
    rw [basic_eq] at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    split at hit
    · injection hit with eq; exact eq.symm
    · contradiction
  rw [id,candidate,List.length_append]
  have ps : (singles F).length≤L := (List.length_filterMap_le _ _ : (singles F).length≤F.length).trans (sizes F r).1
  have names := (sizes _ ((reduce_records F).trans r)).2.1
  have a := pos_le (singles F)
  have b := pos_le (reduce F).flatten
  omega

def liftMeter (u : α) (b : Bool) : Result α→Meter (Result α)
  | .unknown => ⟨.unknown,1⟩
  | .no => ⟨.no,1⟩
  | .yes xs =>
    if b then ⟨.yes (u::xs),2⟩ else
      let s:=collect (fun i:α=>⟨if i=u then none else some i,2⟩) xs
      ⟨.yes s.value,s.work+2⟩

theorem lift_value (u : α) (b : Bool) (r : Result α) : (liftMeter u b r).value=lift u b r := by
  cases r with
  | unknown => rfl
  | no => rfl
  | yes xs =>
    cases b
    · simp only [liftMeter,lift,put,Bool.false_eq_true,if_false,collect_value,Result.yes.injEq]
      rw [←List.filterMap_eq_filter]; apply congrArg (fun f : α→Option α => xs.filterMap f)
      funext i; by_cases h : i=u <;> simp [Option.guard,h]
    · rfl

def trialMeter (F : CNF α) (u : α) (b : Bool) : Meter (Result α) :=
  let small := ClausePairBlindRestriction.report F u b
  let q := basicMeter small.value
  let fix := liftMeter u b q.value
  ⟨fix.value,small.work+q.work+fix.work+3⟩

theorem trial_value (F : CNF α) (u : α) (b : Bool) : (trialMeter F u b).value=trial F u b := by
  simp [trialMeter,ClausePairBlindRestriction.report_value,basic_value,lift_value,trial]

theorem trial_work (F : CNF α) (u : α) (b : Bool) (r : LocalCNF.records F≤L) :
    (trialMeter F u b).work≤85*(L+1)^3 := by
  have restrictCost := ClausePairBlindRestriction.report_work F u b
  have small := (ClausePairBlindRestriction.record_bound F u b).trans r
  have base := basic_work _ small
  simp only [trialMeter,ClausePairBlindRestriction.report_value,basic_value]
  cases h : basic (restrict F u b) with
  | unknown => simp only [liftMeter]; ring_nf at *; omega
  | no => simp only [liftMeter]; ring_nf at *; omega
  | yes xs =>
    have len := yes_size _ _ h small
    have t := collect_work (fun i:α=>⟨if i=u then none else some i,2⟩) xs 2 (fun _ _=>le_rfl)
    cases b <;> simp only [liftMeter,Bool.false_eq_true,if_false,if_true] <;> ring_nf at * <;> omega

def scanMeter (F : CNF α) : List α→Meter (Result α)
  | [] => basicMeter F
  | u::us =>
    let l:=trialMeter F u false
    let r:=trialMeter F u true
    let cost:=l.work+r.work+2
    match combine l.value r.value with
    | .unknown => let rest:=scanMeter F us; ⟨rest.value,cost+rest.work+1⟩
    | .no => ⟨.no,cost⟩ | .yes a => ⟨.yes a,cost⟩

private theorem combined (F : CNF α) (u : α) : combine (trial F u false) (trial F u true)=splitOn F u := rfl

theorem scan_value (F : CNF α) (us : List α) : (scanMeter F us).value=scan F us := by
  induction us with
  | nil => exact basic_value F
  | cons u us ih => cases h:splitOn F u <;> simp [scanMeter,trial_value,combined,scan,h,ih]

theorem scan_work (F : CNF α) (us : List α) (r : LocalCNF.records F≤L) :
    (scanMeter F us).work≤175*(L+1)^3*(us.length+1) := by
  induction us with
  | nil => simpa using (basic_work F r).trans (Nat.mul_le_mul_right _ (by decide : 60≤175))
  | cons u us ih =>
    have a:=trial_work F u false r
    have b:=trial_work F u true r
    cases h:splitOn F u <;> simp only [scanMeter,trial_value,combined,h,List.length_cons] <;> ring_nf at * <;> omega

def search (F : CNF α) : Meter (Result α) :=
  let flat:=joined F
  let names:=collect (fun l : Lit α => ⟨some l.1,1⟩) flat.value
  let s:=scanMeter F names.value
  ⟨s.value,flat.work+names.work+s.work+2⟩

theorem search_value (F : CNF α) : (search F).value=solve F := by
  simp [search,joined_value,collect_value,scan_value,solve,keys,List.filterMap_eq_map]

theorem search_work (F : CNF α) (r : LocalCNF.records F≤L) : (search F).work≤190*(L+1)^4 := by
  have s := sizes F r
  have count : (keys F).length≤L := by simpa only [keys,List.length_map] using s.2.1
  have k := collect_work (fun l : Lit α=>⟨some l.1,1⟩) F.flatten 1 (fun _ _=>le_rfl)
  have run := scan_work F (keys F) r
  have bound := Nat.mul_le_mul_left (175*(L+1)^3) (Nat.add_le_add_right count 1)
  have namesValue : (collect (fun l : Lit α=>⟨some l.1,1⟩) F.flatten).value=keys F := by
    rw [collect_value]; change List.filterMap (some ∘ Prod.fst) F.flatten=_; rw [List.filterMap_eq_map]; rfl
  have ne := s.2.1
  simp only [search,joined_value,joined_work,namesValue]
  ring_nf at *; omega

open private parsed_records from PhysicalPnp.ClausePairBlindRestrictionRaw

def rawReport (w : Word) : Meter (Result ℕ) :=
  let p:=ClauseLocalBlocks.parseNames w
  match p.value with
  | none => ⟨.no,p.work+1⟩
  | some F => let job:=search F; ⟨job.value,p.work+job.work+2⟩

theorem raw_value (w : Word) : (rawReport w).value=raw w := by
  cases h:HistoryCNF.parse w <;> simp [rawReport,ClauseLocalBlocks.parseNames_value,search_value,raw,h]

theorem raw_work (w : Word) : (rawReport w).work≤212*(w.length+1)^4 := by
  have parse := ClauseLocalBlocks.parseNames_work w
  cases h:HistoryCNF.parse w with
  | none => simp [rawReport,ClauseLocalBlocks.parseNames_value,h]; ring_nf at *; omega
  | some F =>
    have finish := search_work F (parsed_records w F h)
    simp only [rawReport,ClauseLocalBlocks.parseNames_value,h]
    ring_nf at *; omega

end PhysicalPnp.AnchoredPhaseReader.Work
