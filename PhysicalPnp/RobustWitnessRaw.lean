import PhysicalPnp.RobustWitnessField
import PhysicalPnp.ClauseLocalBlocksPack

/-! Dense parsing and public evaluation of the scalar witness field. The
circuit uses comparisons, additions, subtractions and multiplication by
small public integers. The meter charges indexed scalar operations and
includes materializing the tautological rows. -/
namespace PhysicalPnp.RobustWitness

open Std.Sat Set

structure Board where
  names : ℕ
  source : Formula names

def boardOf : Option SpectralRawFormula.Packed→Board
  | none=>⟨0,[[]]⟩
  | some p=>⟨p.names.length,p.formula⟩

def load (x : Word) : Board := boardOf (SpectralRawFormula.parse x)

/-- The public parser's work includes reading the raw binary names and
replacing them by indices in the occurring-name directory. -/
def prepare (x : Word) : ClauseEnergyPolynomial.Meter Board :=
  let p:=ClauseLocalBlocks.parsePacked x
  ⟨boardOf p.value,p.work+2⟩

theorem prepare_value (x : Word) : (prepare x).value=load x := by simp [prepare,load,ClauseLocalBlocks.parsePacked_value]
theorem prepare_work (x : Word) : (prepare x).work≤35*(x.length+1)^3+2 := Nat.add_le_add_right (ClauseLocalBlocks.parsePacked_work x) _

theorem load_sat (x : Word) : (∃s,(load x).source.eval s=true) ↔ HistoryCNF.BinarySAT x := by
  have models (o : Option SpectralRawFormula.Packed) : (∃s,(boardOf o).source.eval s=true) ↔
      ∃p,o=some p ∧ ∃s,p.formula.eval s=true := by cases o <;> simp [boardOf]
  exact (models _).trans (SpectralRawFormula.parse_sat x).symm

def literals (F : Formula n) : ℕ := (F.map List.length).sum

private theorem guards_width (n : ℕ) : ((guards n).map List.length)=List.replicate n 2 := by
  rw [guards,List.map_ofFn]
  change List.ofFn (fun _ : Fin n=>(2:ℕ))=_
  simp

theorem program_size (F : Formula n) : (program F).length=F.length+n ∧ literals (program F)=literals F+2*n := by
  have count : (guards n).length=n:=List.length_ofFn
  simp [program,literals,count,guards_width,Nat.mul_comm]

theorem dimension (x : Word) : (load x).names+1≤x.length+1 := by
  cases h:SpectralRawFormula.parse x with
  | none=>simp [load,h,boardOf]
  | some p=>have h' := SpectralRawFormula.parse_budget x p h;simp only [load,h,boardOf];omega

section Evaluator
variable {K : Type*} [Field K] [LinearOrder K]
abbrev Meter:=ClauseEnergyPolynomial.Meter

private def rowReport : CNF.Clause (Fin n)→(Fin n→K)→Meter K
  | [],_=>⟨0,1⟩
  | l::ls,r=>let s:=rowReport ls r;⟨max (literal l r) s.value,s.work+3⟩

private def clauseReport : Formula n→(Fin n→K)→Meter K
  | [],_=>⟨1,1⟩
  | c::cs,r=>let a:=rowReport c r;let b:=clauseReport cs r;⟨min a.value b.value,a.work+b.work+1⟩

/-- A coordinate load, optional signed complement and maximum are charged
per literal. Clause minima, constants, the output and guard assembly are
charged separately. The arithmetic cost of a scalar depends on its backend. -/
def report (F : Formula n) (u : Point K n) : Meter K :=
  let q:=clauseReport (program F) u.1
  ⟨3-4*q.value+2*u.2,q.work+4+(F.length+5*n+1)⟩

private theorem row_report (c : CNF.Clause (Fin n)) (r : Fin n→K) :
    (rowReport c r).value=row c r ∧ (rowReport c r).work=3*c.length+1 := by
  induction c with
  | nil=>simp [rowReport,row]
  | cons l ls ih=>simp [rowReport,row,ih,Nat.mul_add,Nat.add_comm,Nat.add_left_comm]

private theorem clauses_report (F : Formula n) (r : Fin n→K) :
    (clauseReport F r).value=conjunction F r ∧ (clauseReport F r).work=2*F.length+3*literals F+1 := by
  induction F with
  | nil=>simp [clauseReport,conjunction,literals]
  | cons c cs ih=>
    have lit : literals (c::cs)=c.length+literals cs:=rfl
    simp only [clauseReport,conjunction,(row_report c r).1,(row_report c r).2,ih.1,ih.2,lit,List.length_cons,true_and];omega

theorem report_value (F : Formula n) (u : Point K n) : (report F u).value=field F u := by
  simp [report,field,score,(clauses_report (program F) u.1).1]

theorem report_work (F : Formula n) (u : Point K n) :
    (report F u).work=6+3*F.length+3*literals F+13*n := by
  simp only [report,(clauses_report (program F) u.1).2,(program_size F).1,(program_size F).2];omega

theorem raw_work (x : Word) (u : Point K (load x).names) : (report (load x).source u).work≤9*(x.length+1) := by
  rw [report_work]
  cases h:SpectralRawFormula.parse x with
  | none=>
    rw [show load x=⟨0,[[]]⟩ by rw [load,h];rfl]
    change 9≤9*(x.length+1);omega
  | some p=>
    obtain ⟨a,b⟩:=SpectralRawFormula.parse_budget x p h
    rw [show load x=⟨p.names.length,p.formula⟩ by rw [load,h];rfl]
    change 6+3*p.formula.length+3*(p.formula.map List.length).sum+13*p.names.length≤_;omega

end Evaluator

noncomputable section

theorem raw_robust (x : Word) (g : Point ℝ (load x).names→ℝ) (cont : ContinuousOn g {u | Cube u})
    (close : ∀u,Cube u→|g u-field (load x).source u|<1) :
    (∃u,Cube u ∧ g u=0) ↔ HistoryCNF.BinarySAT x := (robust_iff _ g cont close).trans (load_sat x)

theorem raw_zero (x : Word) : (∃u,Cube u ∧ field (load x).source u=0) ↔ HistoryCNF.BinarySAT x :=
  raw_robust _ _ (continuous _).continuousOn (by simp)

theorem raw_no_gap (x : Word) (no : ¬HistoryCNF.BinarySAT x) (u : Point ℝ (load x).names) (inside : Cube u) :
    1≤field (load x).source u := no_gap _ (fun h=>no ((load_sat x).mp h)) u inside

end
end PhysicalPnp.RobustWitness
