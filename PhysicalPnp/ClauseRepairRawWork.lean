import PhysicalPnp.ClauseRepairRawWorkBlocks
import PhysicalPnp.ClauseLocalBlocksWork

/-! From a binary word to a checked assignment in its original numeric
names. The work counts the raw parser, dense naming, scope tables, Gaussian
search, and one final packed CNF traversal. The original names and the
materialized assignment are shared by the returned record. The meter uses
indexed word operations. -/
namespace PhysicalPnp.ClauseRepairRawWork

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open ClauseLocalAffine (Bits Block)
open ClauseRepairRaw (Method)
open ClauseLocalBlocks (Front)
open SpectralRawFormula (Packed)
open SpectralRawSearch (Result)

/-- Each addressed literal costs one array read and one sign comparison. -/
def readClause (x : Bits n) : CNF.Clause (Fin n)→Meter Bool
  | [] => ⟨false,1⟩
  | l::ls =>
    if x l.1=l.2 then ⟨true,2⟩ else
      let tail := readClause x ls
      ⟨tail.value,tail.work+2⟩

theorem readClause_spec (c : CNF.Clause (Fin n)) (x : Bits n) :
    (readClause x c).value=c.eval x ∧ (readClause x c).work≤2*c.length+1 := by
  induction c with
  | nil => exact ⟨rfl,Nat.le_refl 1⟩
  | cons l c ih =>
    by_cases hit : x l.1=l.2 <;> simp [readClause,hit,ih.1] <;> omega

def check (x : Bits n) : CNF (Fin n)→Meter Bool
  | [] => ⟨true,1⟩
  | c::cs =>
    let top := readClause x c
    if top.value then
      let tail := check x cs
      ⟨tail.value,top.work+tail.work+1⟩
    else ⟨false,top.work+1⟩

theorem check_spec (F : CNF (Fin n)) (x : Bits n) :
    (check x F).value=F.eval x ∧ (check x F).work≤2*LocalCNF.records F+1 := by
  induction F with
  | nil => exact ⟨rfl,Nat.le_refl 1⟩
  | cons c F ih =>
    have head := readClause_spec c x
    cases h : c.eval x <;> simp only [check,head.1,h,Bool.false_eq_true,if_true,if_false,
      CNF.eval_cons,Bool.false_and,Bool.true_and,ih.1,true_and] <;>
      change _≤2*(1+c.length+LocalCNF.records F)+1 <;> omega

def finish (method : Method) : Front→Meter (Option Result)
  | .malformed | .wide => ⟨none,1⟩
  | .loaded p bs =>
    let job := blocks method bs
    match job.value with
    | none => ⟨none,job.work+1⟩
    | some bits =>
      let valid := check bits.get p.formula
      ⟨if valid.value then some ⟨p,bits.get⟩ else none,job.work+valid.work+2⟩

theorem loaded_value (method : Method) (p : Packed) (bs : List (Block p.names.length)) :
    (finish method (.loaded p bs)).value=(method.tryBlocks bs).bind
      (fun a=>if p.formula.eval a then some ⟨p,a⟩ else none) := by
  rw [←blocks_value]
  cases h : (blocks method bs).value with
  | none => simp [finish,h]
  | some v => simp [finish,h,(check_spec p.formula v.get).1]

theorem loaded_work (method : Method) (p : Packed) (bs : List (Block p.names.length)) :
    (finish method (.loaded p bs)).work≤blocksBound method p.names.length bs.length+
      2*LocalCNF.records p.formula+3 := by
  have q := blocks_work method bs
  cases h : (blocks method bs).value with
  | none => simp only [finish,h]; omega
  | some v => have finalCheck := (check_spec p.formula v.get).2; simp only [finish,h]; omega

/-- Carry the original decoded names alongside an eager solution vector. -/
def report (method : Method) (w : Word) : Meter (Option Result) :=
  let front := ClauseLocalBlocks.prepare w
  let solved := finish method front.value
  ⟨solved.value,front.work+solved.work+1⟩

theorem report_value (method : Method) (w : Word) : (report method w).value=ClauseRepairRaw.search method w := by
  simp only [report,ClauseLocalBlocks.prepare_value,ClauseRepairRaw.search]
  cases parsed : SpectralRawFormula.parse w with
  | none => simp [ClauseLocalBlocks.parse,parsed,finish]
  | some p =>
    cases fits : ClauseLocalBlocks.fits p.formula with
    | false => simp [ClauseLocalBlocks.parse,parsed,fits,ClauseRepairRaw.load,finish]
    | true => simp [ClauseLocalBlocks.parse,parsed,fits,ClauseRepairRaw.load,loaded_value]

def bound (method : Method) (L : ℕ) :=
  ClauseLocalBlocks.prepareBound L+blocksBound method L L+2*L+4

theorem report_work (method : Method) (w : Word) : (report method w).work≤bound method w.length := by
  have prep := ClauseLocalBlocks.prepare_work w
  unfold report bound
  dsimp only
  rw [ClauseLocalBlocks.prepare_value]
  cases parsed : SpectralRawFormula.parse w with
  | none => simp only [ClauseLocalBlocks.parse,parsed,finish]; omega
  | some p =>
    obtain ⟨width,clauses,records⟩ := SpectralRawFormula.parameter_bounds w p parsed
    cases fits : ClauseLocalBlocks.fits p.formula with
    | false => simp only [ClauseLocalBlocks.parse,parsed,fits,Bool.false_eq_true,if_false,finish]; omega
    | true =>
      simp only [ClauseLocalBlocks.parse,parsed,fits,if_true]
      have cost := loaded_work method p (ClauseLocalBlocks.groups p.formula)
      have mono := blocks_mono method width ((ClauseLocalBlocks.group_count p.formula).trans clauses)
      omega

/-- One explicit uniform polynomial in the original number of input bits.
Its coefficient is a coarse bound for the indexed-record implementation. -/
theorem polynomial (method : Method) (L : ℕ) : bound method L≤1000000*(L+1)^5 := by
  cases method <;>
    unfold bound ClauseLocalBlocks.prepareBound blocksBound blockBound
      ClauseLocalAffineWork.solverBound ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound <;>
    ring_nf <;> omega

theorem certificate (method : Method) (w : Word) (r : Result) (hit : (report method w).value=some r) :
    (∃ F : CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 :=
  ClauseRepairRaw.certificate method w r ((report_value method w).symm.trans hit)

end PhysicalPnp.ClauseRepairRawWork
