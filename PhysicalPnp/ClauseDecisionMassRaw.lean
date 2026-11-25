import PhysicalPnp.ClauseDecisionMassFamily
import PhysicalPnp.ClauseOccurrenceQuotientPacking
import PhysicalPnp.ParityComposition

/-! The exact counts survive the ordinary variable-length binary spelling
and the public occurrence-directory renumbering. The two outputs share
every bit except a sign in their eighth tape cell. -/

namespace PhysicalPnp.ClauseDecisionMass.Family

open Std.Sat
open RobustWitness (Formula load)
open ClauseSpectralCompleteness (modelCount)

def file (F : Formula n) (tag : Bool) := HistoryCNF.serialize (formula F tag)

theorem full (F : Formula n) (tag : Bool) : ClauseOccurrenceQuotient.Full (formula F tag) := by
  intro i
  exact ⟨[(i,true),(i,false)],List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩),by simp⟩

open private Models relabelEquiv from PhysicalPnp.ParityComposition

private theorem renamed (F : Formula n) (e : Fin n≃Fin m) : modelCount (F.relabel e)=modelCount F := by
  simpa [Models,modelCount,Fintype.card_subtype] using Fintype.card_congr (relabelEquiv F e)

theorem loaded (F : Formula n) (tag : Bool) :
    (load (file F tag)).names=n+2 ∧
    modelCount (load (file F tag)).source=(if tag then 2^n+modelCount F else 0) := by
  let G:=formula F tag
  let p:=SpectralRawFormula.pack (G.relabel Fin.val)
  have val : load (file F tag)=⟨p.names.length,p.formula⟩ := by
    simp [load,RobustWitness.boardOf,file,SpectralRawFormula.parse,HistoryCNF.parse_serialize,G,p]
  obtain ⟨e,rows,_⟩:=ClauseOccurrenceQuotient.packing_names G (full F tag) Fin.valEmbedding
  rw [val]
  constructor
  · exact (by simpa using (Fintype.card_congr e).symm : p.names.length=n+2)
  · change modelCount p.formula=_
    exact (congrArg modelCount (show p.formula=G.relabel e from rows.symm)).trans
      ((renamed G e).trans (count F tag))

theorem loaded_card (F : Formula n) (tag : Bool) :
    Fintype.card {s : Fin (load (file F tag)).names→Bool // (load (file F tag)).source.eval s=true} =
    if tag then 2^n+modelCount F else 0 := by
  simpa only [modelCount,Fintype.card_subtype] using (loaded F tag).2

theorem file_sat (F : Formula n) (tag : Bool) : HistoryCNF.BinarySAT (file F tag) ↔ tag=true :=
  (HistoryCNF.serialize_sat_iff _).trans (verdict F tag)

def reduce (w : Word) (tag : Bool) := file (load w).source tag

theorem threshold (w : Word) : 2^(load w).names<modelCount (load (reduce w true)).source ↔
    HistoryCNF.BinarySAT w := by
  rw [reduce,(loaded _ true).2,if_pos rfl,←RobustWitness.load_sat,←ClauseSpectralCompleteness.count_pos]
  omega

open private emitFormula emitLiteral frame from PhysicalPnp.HistoryCNF

/-- The suffix after the two unit clauses is identical at both settings. -/
theorem spelling (F : Formula n) (tag : Bool) :
    file F tag=[true,true,false,false,false,true,true,!tag,false,false]++
      HistoryCNF.serialize (bank true F++bank false F++RobustWitness.guards (n+2)) := by
  unfold file formula
  simp only [List.append_assoc]
  simp [HistoryCNF.serialize,emitFormula,pins,control,frame,emitLiteral,CNF.Clause.relabel]

theorem matched_length (F : Formula n) : (file F true).length=(file F false).length := by
  rw [spelling,spelling];rfl

theorem formula_records (F : Formula n) (tag : Bool) :
    LocalCNF.records (formula F tag)=4+2*LocalCNF.records F+4*F.length+3*(n+2) := by
  have guarded (b : Bool) : LocalCNF.records (bank b F)=LocalCNF.records F+2*F.length := by
    induction F with
    | nil => rfl
    | cons c cs ih =>
      change 1+((pivot n,b)::tail b c).length+LocalCNF.records (bank b cs)=
        (1+c.length+LocalCNF.records cs)+2*(cs.length+1)
      simp only [tail,List.length_cons,CNF.Clause.relabel,List.length_map,ih]
      omega
  have guardRecords : LocalCNF.records (RobustWitness.guards (n+2))=3*(n+2) := by
    rw [RobustWitness.guards,LocalCNF.records,List.map_ofFn]
    change (List.ofFn (fun _ : Fin (n+2)=>(3:ℕ))).sum=3*(n+2)
    rw [List.ofFn_const,List.sum_replicate]
    simp [Nat.mul_comm]
  simp only [formula,LocalCNF.records_append,guarded,guardRecords]
  have base : LocalCNF.records (pins n tag)=4:=rfl
  omega

theorem file_bits (F : Formula n) (tag : Bool) :
    (file F tag).length≤1+(2*(n+2).size+3)*(4+2*LocalCNF.records F+4*F.length+3*(n+2)) := by
  simpa only [file,formula_records] using HistoryCNF.serialize_length (formula F tag)

private theorem raw_shape (w : Word) : LocalCNF.records (load w).source≤w.length+1 := by
  cases h:SpectralRawFormula.parse w with
  | none => rw [show load w=⟨0,[[]]⟩ by rw [load,h];rfl];change 1≤w.length+1;omega
  | some p =>
    rw [show load w=⟨p.names.length,p.formula⟩ by rw [load,h];rfl]
    exact (SpectralRawFormula.parameter_bounds w p h).2.2.trans (by omega)

theorem reduction_length (w : Word) (tag : Bool) :
    (reduce w tag).length ≤ 1+(2*w.length+7)*(9*w.length+16) := by
  have small:=raw_shape w
  have vars:=RobustWitness.dimension w
  have clauses := (LocalCNF.counts_le_records (load w).source).1
  have digits : ((load w).names+2).size≤(load w).names+2:=Nat.size_le.mpr Nat.lt_two_pow_self
  exact (file_bits _ tag).trans (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) 1)

end PhysicalPnp.ClauseDecisionMass.Family
