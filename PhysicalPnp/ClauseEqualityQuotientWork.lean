import PhysicalPnp.ClauseEqualityQuotient
import PhysicalPnp.ClauseLocalBlocksWork

/-! Indexed costs for the dense equality quotient. A cell read or write, a
bounded-index comparison, and advancing a list or vector scan have unit cost.
The label update scans each vector once per supplied pair. The clause pass
visits every literal once and rebuilds the literal with the cached label.
The model counts indexed operations on dense labels of at most log₂(n)+1 bits. -/
namespace PhysicalPnp.ClauseEqualityQuotient
open Std.Sat (CNF)
open LocalReferenceSpin (Formula literalCount)
open ClauseEnergyPolynomial (Meter)

def report : List (Pair n) → Meter (Labels n)
  | [] => ⟨Vector.ofFn id,2*n+1⟩
  | e::es =>
    let old := report es
    ⟨merge old.value e,old.work+4*n+8⟩

theorem report_value (es : List (Pair n)) : (report es).value=compile es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [report,compile,ih]

theorem report_work (es : List (Pair n)) : (report es).work=2*n+1+es.length*(4*n+8) := by
  induction es with
  | nil => simp [report]
  | cons e es ih => simp [report,ih,Nat.succ_mul]; omega

private def literalReport (v : Labels n) : CNF.Clause (Fin n) → Meter (CNF.Clause (Fin n))
  | [] => ⟨[],1⟩
  | l::ls =>
    let tail := literalReport v ls
    ⟨(read v l.1,l.2)::tail.value,tail.work+4⟩

private theorem literal_value (v : Labels n) (c : CNF.Clause (Fin n)) :
    (literalReport v c).value=c.relabel (read v) := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [literalReport,CNF.Clause.relabel,ih]

private theorem literal_work (v : Labels n) (c : CNF.Clause (Fin n)) :
    (literalReport v c).work=1+4*c.length := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [literalReport,ih]; omega

def relabelReport (v : Labels n) : Formula n → Meter (Formula n)
  | [] => ⟨[],1⟩
  | c::F =>
    let head := literalReport v c
    let tail := relabelReport v F
    ⟨head.value::tail.value,tail.work+head.work+3⟩

theorem relabel_value (v : Labels n) (F : Formula n) :
    (relabelReport v F).value=F.relabel (read v) := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [relabelReport,ih,literal_value]

theorem relabel_work (v : Labels n) (F : Formula n) :
    (relabelReport v F).work=1+4*F.length+4*literalCount F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [relabelReport,literal_work,ih,literalCount,List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Compute the representatives once, retaining them for reading a model. -/
def prepare (es : List (Pair n)) (F : Formula n) : Meter (Labels n × Formula n) :=
  let labels := report es
  let clauses := relabelReport labels.value F
  ⟨(labels.value,clauses.value),labels.work+clauses.work+1⟩

theorem prepare_value (es : List (Pair n)) (F : Formula n) :
    (prepare es F).value=(compile es,quotient es F) := by
  simp [prepare,report_value,relabel_value,quotient]

theorem prepare_work (es : List (Pair n)) (F : Formula n) :
    (prepare es F).work=es.length*(4*n+8)+2*n+4*F.length+4*literalCount F+3 := by
  simp only [prepare,report_work,relabel_work]
  omega

theorem shape (es : List (Pair n)) (F : Formula n) :
    ((quotient es F).map List.length)=F.map List.length := by
  change (F.relabel _).map List.length=_
  simp [CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def]

theorem clause_count (es : List (Pair n)) (F : Formula n) :
    (quotient es F).length=F.length := List.length_map ..

theorem literal_count (es : List (Pair n)) (F : Formula n) :
    literalCount (quotient es F)=literalCount F := congrArg List.sum (shape es F)

theorem scope_image (f : Fin n→Fin m) (c : CNF.Clause (Fin n)) :
    ClauseLocalBlocks.scope (c.relabel f)=(ClauseLocalBlocks.scope c).image f := by
  induction c with
  | nil => simp [ClauseLocalBlocks.scope,CNF.Clause.relabel]
  | cons l c ih =>
    simpa [ClauseLocalBlocks.scope,CNF.Clause.relabel] using (congrArg (insert (f l.1)) ih)

theorem narrow (es : List (Pair n)) (F : Formula n) (h : ClauseLocalBlocks.Narrow F) :
    ClauseLocalBlocks.Narrow (quotient es F) := by
  intro c mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  change (ClauseLocalBlocks.scope (d.relabel (rep es))).card≤3
  rw [scope_image]
  exact Finset.card_image_le.trans (h d hd)

theorem packed_work (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (es : List (Pair p.names.length)) (number : es.length≤p.formula.length) :
    (prepare es p.formula).work≤15*(w.length+1)^2 := by
  have ⟨names,shape⟩ := SpectralRawFormula.parse_budget w p parsed
  change 1+2*p.formula.length+3*literalCount p.formula≤w.length at shape
  change p.names.length≤literalCount p.formula at names
  have n : p.names.length≤w.length := by omega
  have esize : es.length≤w.length := by omega
  have pairs := Nat.mul_le_mul esize (Nat.add_le_add_right (Nat.mul_le_mul_left 4 n) 8)
  rw [prepare_work]
  nlinarith only [pairs,n,shape,Nat.zero_le (w.length^2)]

/-- Materialize the assignment at all original sites from one retained label
vector and one returned candidate vector. -/
def restoreReport (v : Labels n) (x : Vector Bool n) : Meter (Vector Bool n) :=
  ⟨Vector.ofFn (fun i => x[(read v i).val]),4*n+1⟩

theorem restore_read (es : List (Pair n)) (x : Vector Bool n) (i : Fin n) :
    (restoreReport (compile es) x).value[i.val]=lift es (fun j=>x[j.val]) i := by
  simp [restoreReport,lift,read]

theorem restore_work (v : Labels n) (x : Vector Bool n) : (restoreReport v x).work=4*n+1 := rfl

def original (p : SpectralRawFormula.Packed) (es : List (Pair p.names.length))
    (x : Fin p.names.length→Bool) : ℕ→Bool :=
  SpectralRawFormula.extend p (lift es x)

theorem original_model (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (es : List (Pair p.names.length)) (x : Fin p.names.length→Bool) (pass : (quotient es p.formula).eval x=true) :
    ∃ F : CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval (original p es x)=true := by
  obtain ⟨F,raw,rfl⟩ := (SpectralRawFormula.parse_eq w p).mp parsed
  refine ⟨F,raw,(HotReadout.violations_zero ..).mp ?_⟩
  rw [original,SpectralRawFormula.extend_energy]
  exact (HotReadout.violations_zero ..).mpr (lift_model _ _ _ pass)

end PhysicalPnp.ClauseEqualityQuotient
