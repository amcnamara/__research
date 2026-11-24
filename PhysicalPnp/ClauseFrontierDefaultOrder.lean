import PhysicalPnp.ClauseFrontierProjectionRun
import PhysicalPnp.ClauseOverlapLadderShape
import PhysicalPnp.FixedSearchDotWitnessFiles

/-! A literal SAT file whose ordinary dense-name order puts both private
paths before their shared separators. A trailing tautology per name
determines the parser's actual order. -/
namespace PhysicalPnp.ClauseFrontier.DefaultOrder

open Std.Sat (CNF)
open ClauseOverlapLadder (count separator common total)
open FixedSearch
open private directory from PhysicalPnp.FixedSearchDotWitnessFiles
open private row_coordinate from PhysicalPnp.FixedSearchPadded
open private row from PhysicalPnp.SpectralRawFormula
open private source_projects from PhysicalPnp.ClauseFrontierProjectionRun

/-- Two private paths, each with its two endpoint-gadget sites. -/
def hidden (n : ℕ) := (n+1+2)+(n+1+2)
def size (n : ℕ) := hidden n+n

/-- The original ladder uses separator-first labels. The file numbers the
same variables in the reverse block order. -/
def numbering (n : ℕ) : Fin (count n) ≃ Fin (size n) :=
  (finSumFinEquiv (m:=n) (n:=hidden n)).symm.trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv)

@[simp] theorem numbering_separator (i : Fin n) :
    numbering n (separator i)=Fin.natAdd (hidden n) i := by
  have atSep : separator i=(finSumFinEquiv (m:=n) (n:=hidden n)) (.inl i) := rfl
  rw [atSep]
  change finSumFinEquiv (Sum.swap ((finSumFinEquiv (m:=n) (n:=hidden n)).symm (finSumFinEquiv (.inl i))))=_
  rw [Equiv.symm_apply_apply]
  rfl

def formula (n : ℕ) : CNF (Fin (size n)) :=
  (ProjectionRun.source n).relabel (numbering n) ++ FixedSearch.Positive.pad (size n)

def file (n : ℕ) := HistoryCNF.serialize (formula n)

def prepared (n : ℕ) : SpectralRawFormula.Packed :=
  ⟨List.range (size n), Padded.dense (formula n)⟩

theorem parsed (n : ℕ) : SpectralRawFormula.parse (file n)=some (prepared n) := by
  rw [file,SpectralRawFormula.parse,HistoryCNF.parse_serialize]
  apply congrArg some
  unfold SpectralRawFormula.pack
  dsimp only
  rw [show SpectralRawFormula.names ((formula n).relabel Fin.val)=List.range (size n)
      from directory _]
  apply congrArg (SpectralRawFormula.Packed.mk _)
  simp [Padded.dense,CNF.relabel,List.map_map,Function.comp_def,row_coordinate]

def chart (n : ℕ) : Fin (count n) ≃ Fin (prepared n).names.length :=
  (numbering n).trans (finCongr (List.length_range (n:=size n)).symm)

@[simp] theorem chart_separator_val (i : Fin n) :
    (chart n (separator i)).val=hidden n+i.val := by
  simp [chart]

theorem prepared_eval (n : ℕ) (z : Fin (prepared n).names.length→Bool) :
    (prepared n).formula.eval z=(ProjectionRun.source n).eval (z ∘ chart n) := by
  change (Padded.dense (formula n)).eval z=_
  rw [Padded.dense,CNF.eval_relabel,formula]
  rw [show CNF.eval (z ∘ Padded.coordinate) (_ ++ _)=(_ && _) from List.all_append]
  change (((ProjectionRun.source n).relabel (numbering n)).eval (z ∘ Padded.coordinate) &&
    (Positive.pad (size n)).eval (z ∘ Padded.coordinate))=_
  rw [FixedSearch.Positive.pad_accepted,Bool.and_true,CNF.eval_relabel]
  rfl

private theorem rowCount (F : CNF α) :
    LocalCNF.records F=F.length+(F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change 1+c.length+LocalCNF.records F=(F.length+1)+(c.length+(F.map List.length).sum)
    omega

theorem records (n : ℕ) : LocalCNF.records (formula n)=41*(n+2) := by
  rw [formula,LocalCNF.records_append,LocalCNF.records_relabel,rowCount]
  simp only [ProjectionRun.source,ClauseOverlapLadder.clause_count,ClauseOverlapLadder.literal_count]
  have pad : LocalCNF.records (FixedSearch.Positive.pad (size n))=3*size n := by
    simp [FixedSearch.Positive.pad,FixedSearch.Positive.taut,LocalCNF.records,List.ofFn_eq_map,
      List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  rw [pad]
  unfold size hidden
  omega

theorem file_length (n : ℕ) :
    (file n).length≤1+(2*(size n).size+3)*(41*(n+2)) := by
  simpa only [file,records] using HistoryCNF.serialize_length (formula n)

theorem file_bound (n : ℕ) : (file n).length≤310*(n+2)^2 := by
  apply (file_length n).trans
  have bits : (size n).size≤size n := Nat.size_le.mpr (size n).lt_two_pow_self
  have eq : size n=3*(n+2) := by unfold size hidden; omega
  have le := Nat.mul_le_mul_right (41*(n+2)) (show 2*(size n).size+3≤2*(3*(n+2))+3 by omega)
  nlinarith

end PhysicalPnp.ClauseFrontier.DefaultOrder
