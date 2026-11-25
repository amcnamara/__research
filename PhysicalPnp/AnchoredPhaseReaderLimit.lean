import PhysicalPnp.AnchoredPhaseReaderSearch
import PhysicalPnp.ClauseOverlapCube
import PhysicalPnp.FixedSearchLast
import PhysicalPnp.VerifierMaskHornSharp

/-! A matched proper three-variable control for the one-variable phase
reader. Changing one sign restores the missing clause of the complete cube.
The positive file has one valuation on its named sites and multiple
accepting occurrence masks on its original binary spelling. -/

namespace PhysicalPnp.AnchoredPhaseReader.Limit

open Std.Sat (CNF)
open ClauseOverlapCube (clause)

def formula (spare : Bool) : CNF (Fin 3) :=
  (List.range 8).map (fun j=>clause (if spare && (j==0) then 1 else j))

def file (spare : Bool) : Word := HistoryCNF.serialize (formula spare)

theorem parsed (spare : Bool) :
    HistoryCNF.parse (file spare)=some ((formula spare).relabel Fin.val) :=
  HistoryCNF.parse_serialize _

theorem shape (spare : Bool) :
    (formula spare).map (List.map Prod.fst)=List.replicate 8 [0,1,2] := by cases spare <;> decide

theorem proper (spare : Bool) : ∀c∈formula spare,(c.map Prod.fst).Nodup ∧ c.length=3 := by
  cases spare <;> decide

/-- The positive file's only assignment on its three names is 000. -/
theorem unique_model (spare : Bool) (x : Fin 3→Bool) :
    (formula spare).eval x=true ↔ spare=true ∧ x=fun _=>false := by
  revert spare x
  decide

theorem numeric_model (spare : Bool) (a : ℕ→Bool) :
    ((formula spare).relabel Fin.val).eval a=true ↔ spare=true ∧ ∀i : Fin 3,a i.val=false := by
  rw [CNF.eval_relabel,unique_model]
  simp only [funext_iff,Function.comp_apply]

theorem sat (spare : Bool) : HistoryCNF.BinarySAT (file spare) ↔ spare=true := by
  rw [file,HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨a,hit⟩=>((unique_model spare a).mp hit).1,
    fun yes=>⟨_,(unique_model spare (fun _=>false)).mpr ⟨yes,rfl⟩⟩⟩

private theorem names (spare : Bool) :
    SpectralRawFormula.names ((formula spare).relabel Fin.val)=[0,1,2] := by
  cases spare <;> decide

/-- Truth assignments and occurrence masks are separate interfaces.
The three clauses with two true literals contribute three choices each.
The all-negative clause contributes seven. -/
theorem masks (spare : Bool) : Nat.card (VerifierProjectionLine.Fiber (file spare) true)=
    if spare then 189 else 0 := by
  rw [VerifierMaskHornSharp.unique_product _ _ (parsed spare) (fun _=>false) ?_]
  · cases spare <;> decide
  · intro a model i hi
    have small : i<3 := by rw [names] at hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    exact ((numeric_model spare a).mp model).2 ⟨i,small⟩

set_option maxRecDepth 8192 in
theorem probes (spare : Bool) (i : Fin 3) (v : Bool) :
    trial ((formula spare).relabel Fin.val) i.val v=.unknown := by
  revert spare i v
  decide

set_option maxRecDepth 8192 in
theorem unknown (spare : Bool) : raw (file spare)=.unknown := by
  rw [raw,parsed]
  cases spare <;> decide

theorem undecided (spare : Bool) : read (file spare)=none := by rw [read,unknown]; rfl

open private spelled spelling written from PhysicalPnp.FixedSearchLast

private def digits (i : Fin 3) : Word :=
  if i=0 then [] else if i=1 then [true] else [false,true]

private theorem digits_eq (i : Fin 3) : i.val.bits=digits i := by
  fin_cases i
  · exact Nat.zero_bits
  · exact Nat.one_bits
  · exact (Nat.bit0_bits 1 (by decide)).trans (congrArg (false::·) Nat.one_bits)

private def bytes (b : Bool) : Word :=
  BinarySATRaw.code ((formula b).map (List.map (fun l=>(digits l.1,l.2))))

private theorem file_bytes (b : Bool) : file b=bytes b := by
  rw [file,←written]
  apply congrArg BinarySATRaw.code
  apply List.map_congr_left
  intro c _
  simp only [spelling,digits_eq]

set_option maxRecDepth 16384 in
theorem file_length (spare : Bool) : (file spare).length=137 := by rw [file_bytes]; cases spare <;> decide

set_option maxRecDepth 16384 in
theorem one_bit :
    ∃ front back : Word,front.length=10 ∧ file true=front++[false]++back ∧
      file false=front++[true]++back := by
  simp only [file_bytes]
  refine ⟨(bytes false).take 10,(bytes false).drop 11,?_⟩
  decide

end PhysicalPnp.AnchoredPhaseReader.Limit
