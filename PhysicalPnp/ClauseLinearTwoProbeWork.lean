import PhysicalPnp.ClauseLinearTwoProbeRaw
import PhysicalPnp.ClausePairBlindRestrictionRaw

/-! A counted implementation from the first binary symbol through both
restrictions and signed binary consistency on every tested pair. Work uses
the repository's indexed list- and table-operation convention. -/
namespace PhysicalPnp.ClauseLinearTwoProbe
open LocalReferenceSpin (Formula)
open ClausePairBlindRestriction (restrict)
open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed)
open private makeRows make_value make_work from PhysicalPnp.ClausePairProbeWork

def probeReport (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) : Meter Bool :=
  let first := ClausePairBlindRestriction.report F i a
  let second := ClausePairBlindRestriction.report first.value j b
  let rows := makeRows i second.value
  let solved := GroundReadoutBinarySolver.metered (((j,b),(j,b))::((i,a),(i,a))::rows.value)
  ⟨solved.value.isNone,first.work+second.work+rows.work+solved.steps+4⟩

theorem probe_value (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) :
    (probeReport F i a j b).value=impossible F i a j b := by
  simp [probeReport,ClausePairBlindRestriction.report_value,make_value,GroundReadoutBinarySolver.metered_solve,
    impossible,candidate,system,ClausePairProbe.system,residual]

def probeBudget (n m L : ℕ) := 8*L+7*m+32*(2*m+3)*(n+1)^2+128*(n+1)^3+8

theorem probe_work (F : Formula n) (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) :
    (probeReport F i a j b).work≤probeBudget n F.length (LocalCNF.records F) := by
  let A := restrict F i a
  let R := residual F i a j b
  have size := ClausePairBlindRestriction.record_bound F i a
  have scan1 := ClausePairBlindRestriction.report_work F i a
  have scan2 := ClausePairBlindRestriction.report_work A j b
  have m1 : A.length≤F.length := List.length_filterMap_le ..
  have m2 : R.length≤A.length := List.length_filterMap_le ..
  have terms := ClausePairProbe.system_count R i a
  have len : (system F i a j b).length+1≤2*F.length+3 := by
    change (ClausePairProbe.system R i a).length+1+1≤_
    omega
  have limit := Nat.add_le_add_right (Nat.mul_le_mul_right ((n+1)^2) (Nat.mul_le_mul_left 32 len)) (128*(n+1)^3)
  have solve := (GroundReadoutBinarySolver.work_bound (system F i a j b)).trans limit
  change LocalCNF.records A≤LocalCNF.records F at size
  simp only [probeReport,ClausePairBlindRestriction.report_value,make_work,make_value]
  change (ClausePairBlindRestriction.report F i a).work+(ClausePairBlindRestriction.report A j b).work+
    (7*R.length+1)+GroundReadoutBinarySolver.work (system F i a j b)+4≤_
  unfold probeBudget
  omega

private def testReport (F : Formula n) (p q : Setting n) : Meter Bool :=
  if p.1<q.1 then
    let tested := probeReport F p.1 p.2 q.1 q.2
    ⟨tested.value,tested.work+1⟩
  else ⟨false,1⟩

private theorem test_value (F : Formula n) (p q : Setting n) : (testReport F p q).value=test F p q := by
  by_cases ordered : p.1<q.1 <;> simp [testReport,test,ordered,probe_value]

private theorem test_work (F : Formula n) (p q : Setting n) :
    (testReport F p q).work≤probeBudget n F.length (LocalCNF.records F)+1 := by
  by_cases ordered : p.1<q.1
  · simp [testReport,ordered,probe_work]
  · simp [testReport,ordered]

private def firstTrue (f : α→Meter Bool) : List α→Meter Bool
  | [] => ⟨false,1⟩
  | p::ps =>
    let head := f p
    if head.value then ⟨true,head.work+2⟩ else
      let rest := firstTrue f ps
      ⟨rest.value,head.work+rest.work+2⟩

private theorem first_value (f : α→Meter Bool) (xs : List α) :
    (firstTrue f xs).value=xs.any (fun v=>(f v).value) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases h : (f p).value <;> simp [firstTrue,h,ih]

private theorem first_work (f : α→Meter Bool) (xs : List α) (B : ℕ) (bound : ∀ p,(f p).work≤B) :
    (firstTrue f xs).work≤1+xs.length*(B+2) := by
  induction xs with
  | nil => simp [firstTrue]
  | cons p xs ih =>
    have top := bound p
    cases h : (f p).value <;> simp [firstTrue,h,Nat.succ_mul] <;> omega

/-- Reuse one list of two settings per site in both scan loops. Clause and
index generation costs are charged even when a true answer stops the loops. -/
private def loaded (p : Packed) : Meter Bool :=
  let qs := ClausePairProbe.queries p.names.length
  let found := firstTrue (fun u=>firstTrue (testReport p.formula u) qs) qs
  ⟨found.value,found.work+8*p.names.length+2⟩

private theorem loaded_value (p : Packed) : (loaded p).value=anyExcluded p.formula := by
  simp [loaded,first_value,test_value,anyExcluded]

def rawReport (w : Word) : Meter (Option Bool) :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some p =>
    let result := loaded p
    ⟨some result.value,parsed.work+result.work+1⟩

theorem raw_value (w : Word) : (rawReport w).value=raw w := by
  cases h : SpectralRawFormula.parse w <;> simp [rawReport,raw,ClauseLocalBlocks.parsePacked_value,h,loaded_value]

def scanBudget (L : ℕ) := 1+2*L*(1+2*L*(probeBudget L L L+3)+2)+8*L+2

private theorem loaded_work (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p) :
    (loaded p).work≤scanBudget w.length := by
  obtain ⟨nv,cs,rs⟩ := SpectralRawFormula.parameter_bounds w p parsed
  let B := probeBudget w.length w.length w.length
  have le : probeBudget p.names.length p.formula.length (LocalCNF.records p.formula)≤B := by
    unfold B probeBudget
    gcongr
  let qs := ClausePairProbe.queries p.names.length
  have inner (u : Setting p.names.length) :
      (firstTrue (testReport p.formula u) qs).work≤1+2*w.length*(B+3) := by
    apply (first_work _ qs (B+1) (fun v=>(test_work p.formula u v).trans (Nat.add_le_add_right le 1))).trans
    dsimp only [qs]
    rw [ClausePairProbe.query_count]
    gcongr
  have outer := first_work (fun u=>firstTrue (testReport p.formula u) qs) qs _ inner
  unfold loaded
  change (firstTrue (fun u=>firstTrue (testReport p.formula u) qs) qs).work + 8*p.names.length+2≤_
  apply (Nat.add_le_add_right (Nat.add_le_add outer (Nat.mul_le_mul_left 8 nv)) 2).trans
  unfold scanBudget
  dsimp only [qs,B]
  rw [ClausePairProbe.query_count]
  gcongr

theorem raw_work (w : Word) : (rawReport w).work≤1024*(w.length+1)^5 := by
  have read := ClauseLocalBlocks.parsePacked_work w
  cases h : SpectralRawFormula.parse w with
  | none =>
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    ring_nf at read ⊢
    omega
  | some p =>
    have cost := loaded_work w p h
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    unfold scanBudget probeBudget at cost
    ring_nf at read cost ⊢
    omega

end PhysicalPnp.ClauseLinearTwoProbe
