import PhysicalPnp.ClauseCubeMassIndependent
import PhysicalPnp.ClauseCubeMassOverlap
import PhysicalPnp.RobustWitnessRaw
import PhysicalPnp.FixedSearchDotWitnessFiles
import PhysicalPnp.IncidenceBagColorSATMenuRaw
import PhysicalPnp.OraclePhysicalDiagonal

/-! On arbitrary binary SAT inputs the dense directory counts only occurring
names. For typed examples trailing tautologies preserve every declared name
and its coordinate; they add no terms to the inclusion--exclusion table. -/
namespace PhysicalPnp.ClauseCubeMass

open Std.Sat
open RobustWitness (load program guards)

def raw (x : Word) := count (load x).source

theorem raw_count (x : Word) : raw x=Fintype.card {a // (load x).source.eval a=true} := count_eq _

theorem raw_positive (x : Word) : 0<raw x ↔ HistoryCNF.BinarySAT x := by
  rw [raw_count,Fintype.card_pos_iff,nonempty_subtype]
  exact RobustWitness.load_sat x

theorem raw_malformed (x : Word) (h : SpectralRawFormula.parse x=none) : raw x=0 := by
  rw [raw,load,h];rfl

private theorem guard_conflict (i : Fin n) (s : Key n) :
    ¬Consistent (s∪([(i,true),(i,false)] : CNF.Clause (Fin n)).toFinset) := by
  intro good;exact good i (by simp) (by simp)

theorem guard_step (T : Table n) (i : Fin n) : step T [(i,true),(i,false)]=T := by
  have inert (old acc : Table n) :
      subtractInto ([(i,true),(i,false)] : CNF.Clause (Fin n)).toFinset old acc=acc := by
    induction old with
    | nil=>rfl
    | cons p ts ih=>rw [subtractInto,if_neg (guard_conflict i p.1),ih]
  exact inert T T

theorem guarded_table (F : Formula n) : table (program F)=table F := by
  have inert (rows : Formula n) (T : Table n) (h : ∀c∈rows,∃i,c=[(i,true),(i,false)]) :
      rows.foldl step T=T := by
    induction rows generalizing T with
    | nil=>rfl
    | cons c cs ih=>obtain ⟨i,rfl⟩:=h c List.mem_cons_self;rw [List.foldl_cons,guard_step,ih T (fun q hq=>h q (List.mem_cons_of_mem _ hq))]
  rw [table,program,List.foldl_append]
  exact inert _ _ (fun c h=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact ⟨i,rfl⟩)

theorem guarded_closed (F : Formula n) (U : Finset (Key n)) (h : Closed F (·∈U)) :
    Closed (program F) (·∈U) := by
  refine ⟨h.1,?_⟩
  intro c hc s hs ok
  rcases List.mem_append.mp hc with old|guard
  · exact h.2 c old s hs ok
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp guard
    exact False.elim (guard_conflict i s ok)

def file (F : Formula n) := HistoryCNF.serialize (program F)

open private directory from PhysicalPnp.FixedSearchDotWitnessFiles
open private lift_injective relabel_twice from PhysicalPnp.IncidenceBagColorSATMenuRaw

private theorem board_cast (F : Formula k) (h : k=l) : (⟨k,F⟩ : RobustWitness.Board)=⟨l,F.relabel (Fin.cast h)⟩ := by
  subst l;rw [show Fin.cast (rfl : k=k)=id by rfl,CNF.relabel_id]

/-- Dense packing restores all original numeric labels, even unused ones. -/
theorem file_board (F : Formula n) : load (file F)=⟨n,program F⟩ := by
  let p:=SpectralRawFormula.pack ((program F).relabel Fin.val)
  have labels : p.names=List.range n:=directory F
  have len : p.names.length=n := (congrArg List.length labels).trans List.length_range
  have id_ (i : Fin p.names.length) : p.names.get i=i.val := by simp [List.get_eq_getElem,labels]
  have same : p.formula.relabel (Fin.cast len)=program F := by
    apply lift_injective Fin.val Fin.val_injective
    rw [relabel_twice]
    exact (congrArg (fun f=>p.formula.relabel f) (funext (fun i=>(id_ i).symm))).trans (SpectralRawFormula.restore _)
  rw [load,file,SpectralRawFormula.parse,HistoryCNF.parse_serialize]
  exact (board_cast p.formula len).trans (congrArg (RobustWitness.Board.mk _) same)

theorem file_count (F : Formula n) : raw (file F)=count F := by
  rw [raw,file_board];change count (program F)=_;simp only [count,guarded_table]

theorem file_length (F : Formula n) :
    (file F).length≤1+(2*n.size+3)*(LocalCNF.records F+3*n) := by
  have size : LocalCNF.records (guards n)=3*n := by
    simp [guards,LocalCNF.records,List.ofFn_eq_map,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  simpa only [file,program,LocalCNF.records_append,size] using HistoryCNF.serialize_length (program F)

namespace RawExamples

def units (n : ℕ) := Independent.units (List.finRange n)
def width (x : Word) := (table (load x).source).length

theorem unit_width (n : ℕ) : width (file (units n))=2^n := by
  rw [width,file_board];change (table (program (units n))).length=_;rw [guarded_table];exact Independent.exact n

theorem unit_count (n : ℕ) : raw (file (units n))=1 := by
  rw [file_count,count_eq,Fintype.card_eq_one_iff]
  let one : {a : Bits n // (units n).eval a=true}:=⟨fun _=>true,(Independent.eval_iff _).mpr (fun _=>rfl)⟩
  refine ⟨one,fun a=>?_⟩
  apply Subtype.ext;funext i
  exact (Independent.eval_iff _).mp a.property i

theorem unit_bits (n : ℕ) : (file (units n)).length≤1+15*n+10*n^2 := by
  have records : LocalCNF.records (units n)=2*n := by
    simp [units,Independent.units,LocalCNF.records,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  have bound:=file_length (units n)
  rw [records] at bound
  have s:n.size≤n:=Nat.size_le.mpr Nat.lt_two_pow_self
  exact bound.trans (by nlinarith [Nat.mul_le_mul_right (2*n+3*n) s])

/-- Every polynomial in the actual raw length is exceeded by the number
of live table entries on arbitrarily large, uniquely satisfiable inputs. -/
theorem no_polynomial (p : Polynomial ℕ) (start : ℕ) : ∃n>start,
    start<(file (units n)).length ∧ raw (file (units n))=1 ∧
      p.eval (file (units n)).length<width (file (units n)) := by
  let q : Polynomial ℕ:=1+15*Polynomial.X+10*Polynomial.X^2
  obtain ⟨n,hn,large⟩:=OraclePhysical.fresh_length (p.comp q) start
  have names:=RobustWitness.dimension (file (units n))
  rw [file_board] at names
  refine ⟨n,hn,by change n+1≤_ at names;omega,unit_count n,?_⟩
  rw [unit_width]
  exact (MachineReduction.mono p (unit_bits n)).trans_lt (by simpa [q,Polynomial.eval_comp] using large)

/-- Actual attempts on the parsed file, including processing its n
additional tautological directory clauses. -/
theorem overlap_work (n : ℕ) :
    let r:=Work.report (load (file (Overlap.formula n))).source
    r.joins≤2*n*(n+2) ∧ r.probes≤2*n*((n+2)*(2*(n+2)+1)) := by
  rw [file_board]
  obtain ⟨j,p⟩:=Work.bound _ _ (guarded_closed _ _ (Overlap.closed _ (Overlap.every n)))
  have len : (program (Overlap.formula n)).length=2*n:=by simp [program,guards,Overlap.formula];omega
  rw [len] at j p
  have cap:=Overlap.capacity n
  exact ⟨j.trans (Nat.mul_le_mul_left _ cap),p.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul cap (by omega)))⟩

end RawExamples
end PhysicalPnp.ClauseCubeMass
