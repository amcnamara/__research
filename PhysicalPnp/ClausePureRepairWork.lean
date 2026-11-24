import PhysicalPnp.ClausePureRepairRaw
import PhysicalPnp.ClausePureRepairCensus
import PhysicalPnp.ClauseCoverSearchBudget

/-! Public binary-file accounting for the purity repair. The census reads
the literal records in order. A second pass writes the residual. The solver
charges its branches, the restored vector and the original CNF check. -/
namespace PhysicalPnp.ClausePureRepair

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open SpectralRawSearch (Result)

private def rowReport (p : Vector (Option Bool) n) : CNF.Clause (Fin n) → Meter Bool
  | [] => ⟨false,1⟩
  | l::ls =>
    if p.get l.1=some l.2 then ⟨true,3⟩ else
      let rest := rowReport p ls; ⟨rest.value,rest.work+3⟩

private theorem row_spec (p : Vector (Option Bool) n) (c : CNF.Clause (Fin n)) :
    (rowReport p c).value=discharged p.get c ∧ (rowReport p c).work≤3*c.length+1 := by
  induction c with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons l ls ih =>
    by_cases h : p.get l.1=some l.2
    · simp [rowReport,discharged,h]
      omega
    · have miss : (p.get l.1==some l.2)=false := Bool.eq_false_iff.mpr (fun yes => h (beq_iff_eq.mp yes))
      refine ⟨?_,?_⟩
      · simpa [rowReport,discharged,h,miss] using ih.1
      · simp only [rowReport,if_neg h,List.length_cons]
        omega

private def pruneReport (p : Vector (Option Bool) n) : Formula n → Meter (Formula n)
  | [] => ⟨[],1⟩
  | c::F =>
    let check := rowReport p c
    let tail := pruneReport p F
    ⟨if check.value then tail.value else c::tail.value, check.work+tail.work+2⟩

private theorem prune_spec (p : Vector (Option Bool) n) (F : Formula n) :
    (pruneReport p F).value=prune p.get F ∧ (pruneReport p F).work≤3*LocalCNF.records F+1 := by
  induction F with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons c F ih =>
    have h := row_spec p c
    refine ⟨?_,?_⟩
    · cases yes : discharged p.get c <;> simp [pruneReport,prune,ih.1,h.1,yes]
    · simp only [pruneReport,LocalCNF.records,List.map_cons,List.sum_cons] at ih ⊢
      omega

private theorem smaller (p : Vector (Option Bool) n) (F : Formula n) :
    LocalCNF.records (prune p.get F)≤LocalCNF.records F := by
  induction F with
  | nil => exact le_rfl
  | cons c F ih =>
    cases h : discharged p.get c <;> simp [prune,LocalCNF.records,h] at ih ⊢ <;> omega

def report (k : ℕ) (F : Formula n) : Meter (Option (Vector Bool n)) :=
  let p := censusReport F
  let small := pruneReport p.value F
  let job := ClauseCoverSearch.report k small.value
  let spent := p.work+small.work+job.work
  match job.value with
  | none => ⟨none,spent+1⟩
  | some u =>
    let v := restore p.value u
    let ok := ClauseRepairRawWork.check v.get F
    ⟨if ok.value then some v else none,spent+ok.work+4*n+3⟩

theorem report_value (k : ℕ) (F : Formula n) : (report k F).value=run k F := by
  unfold report run
  simp only [census_value,(prune_spec _ _).1,ClauseCoverSearch.value]
  cases hit : ClauseCoverSearch.run k (prune (table F).get F) with
  | none => rfl
  | some v => simp [Option.filter,(ClauseRepairRawWork.check_spec F _).1]

theorem report_work (k : ℕ) (F : Formula n) (L : ℕ) (names : n≤L) (rows : LocalCNF.records F≤L) :
    (report k F).work≤1024*8^k*(L+1)^3 := by
  have flags := census_budget F
  have filtered := (prune_spec (table F) F).2
  have solve := ClauseCoverSearch.work k _ L names ((smaller (table F) F).trans rows)
  let q := 8^k*(L+1)^3
  have budget : (L+1)^3≤q := Nat.le_mul_of_pos_left _ (by positivity)
  change _≤8^k*(512*(L+1)^3) at solve
  have scale : 8^k*(512*(L+1)^3)=512*q := by unfold q; ring
  rw [scale] at solve
  have bound := Nat.mul_le_mul (show n+8≤L+8 by omega) rows
  have spare : (L+8)*L+8*L+5*L+8≤512*(L+1)^3 := by ring_nf; omega
  simp only [report,census_value,(prune_spec _ _).1,ClauseCoverSearch.value]
  rw [Nat.mul_assoc]
  change _≤1024*q
  cases result : ClauseCoverSearch.run k (prune (table F).get F) with
  | none => simp only; omega
  | some v =>
    have verify := (ClauseRepairRawWork.check_spec F (restore (table F) v).get).2
    simp only
    omega

def rawReport (k : ℕ) (w : Word) : Meter (Option Result) :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some p =>
    let job := report k p.formula
    ⟨job.value.map (fun v => ⟨p,v.get⟩),parsed.work+job.work+2⟩

theorem raw_value (k : ℕ) (w : Word) : (rawReport k w).value=search k w := by
  cases h : SpectralRawFormula.parse w <;> simp [rawReport,search,load,ClauseLocalBlocks.parsePacked_value,report_value,h]

theorem raw_work (k : ℕ) (w : Word) : (rawReport k w).work≤2048*8^k*(w.length+1)^3 := by
  let q := 8^k*(w.length+1)^3
  have atLeast : 1≤(w.length+1)^3 := Nat.one_le_pow _ _ (by omega)
  have enough : (w.length+1)^3≤q := Nat.le_mul_of_pos_left _ (by positivity)
  have front := ClauseLocalBlocks.parsePacked_work w
  rw [Nat.mul_assoc]
  change _≤2048*q
  cases h : SpectralRawFormula.parse w with
  | none =>
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    omega
  | some p =>
    obtain ⟨names,_,size⟩ := SpectralRawFormula.parameter_bounds w p h
    have job := report_work k p.formula w.length names size
    rw [Nat.mul_assoc] at job
    change _≤1024*q at job
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    omega

/-- Both matched raw files are decided in cubic indexed work at depth one. -/
theorem repaired_files (k : ℕ) (spare : Bool) :
    let w := ClauseCoverSearchOrder.word k spare
    (rawReport 1 w).value.isSome=spare ∧ (rawReport 1 w).work≤16384*(w.length+1)^3 := by
  refine ⟨?_,?_⟩
  · rw [raw_value,file]
  · exact raw_work 1 _

end PhysicalPnp.ClausePureRepair
