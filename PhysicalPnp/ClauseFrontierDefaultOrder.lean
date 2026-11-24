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

/-- The ordinary recursive search descends through this frontier after k
keys, independent of its later backward witness recovery. -/
def prefixState (cap : Option ℕ) (p : SpectralRawFormula.Packed) (k : ℕ) : Frontier (Fin p.names.length) :=
  ((List.finRange p.names.length).take k).foldl (fun fs i=>step cap i fs) [p.formula]

def actual (cap : Option ℕ) (n : ℕ) := prefixState cap (prepared n) (hidden n)

private theorem search_prefix [DecidableEq α] (cap : Option ℕ) (base : α→Bool)
    (ks tail : List α) (fs : Frontier α) :
    (search cap base (ks++tail) fs).isSome=
      (search cap base tail (ks.foldl (fun fs i=>step cap i fs) fs)).isSome := by
  induction ks generalizing fs with
  | nil => rfl
  | cons i ks ih =>
    simp only [List.cons_append,List.foldl_cons,search]
    rw [←ih]
    cases search cap base (ks++tail) (step cap i fs) <;> rfl

/-- The ordinary raw witness reader passes through the stated prefix before
continuing over the untouched separator variables. -/
theorem recover_after (cap : Option ℕ) (n : ℕ) :
    (recover cap (file n)).isSome=
      (search cap (fun _=>false) ((List.finRange (prepared n).names.length).drop (hidden n))
        (actual cap n)).isSome := by
  rw [recover,parsed]
  have wrapper : ((solve cap (prepared n).formula).bind (fun a=>
      some (TourSwitchClauseRouter.nativeMask (file n) (prepared n) a))).isSome =
      (solve cap (prepared n).formula).isSome := by
    cases solve cap (prepared n).formula <;> rfl
  apply wrapper.trans
  rw [solve]
  let ks := List.finRange (prepared n).names.length
  calc
    _ = (search cap (fun _=>false) (ks.take (hidden n)++ks.drop (hidden n))
        [(prepared n).formula]).isSome := by rw [List.take_append_drop]
    _ = _ := search_prefix cap (fun _=>false) (ks.take (hidden n)) (ks.drop (hidden n)) _

private theorem key_iff (j : Fin d) (h : ℕ) :
    j∈(List.finRange d).take h ↔ j.val<h := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨k,limit,hit⟩
    have e := congrArg Fin.val hit
    simp only [List.getElem_finRange] at e
    exact e ▸ (lt_min_iff.mp limit).1
  · intro small
    refine ⟨j.val,lt_min small (by simp),?_⟩
    exact Fin.ext (by simp)

private theorem separator_of_ge {n : ℕ} (j : Fin (prepared n).names.length)
    (ge : hidden n≤j.val) : ∃i,chart n (separator i)=j := by
  have lt : j.val<hidden n+n := by simpa only [prepared,List.length_range,size] using j.isLt
  refine ⟨⟨j.val-hidden n,by omega⟩, Fin.ext ?_⟩
  rw [chart_separator_val]
  dsimp only
  omega

theorem actual_exact (cap : Option ℕ) (n : ℕ) (x : Fin n→Bool) :
    accepts (actual cap n) (ProjectionRun.visible x ∘ (chart n).symm)=total x := by
  apply Bool.eq_iff_iff.mpr
  rw [actual,prefixState,ProjectionRun.run_iff,←source_projects]
  simp only [accepts,List.any_cons,List.any_nil,Bool.or_false,prepared_eval]
  constructor
  · rintro ⟨a,fixed,yes⟩
    refine ⟨a ∘ chart n,?_,yes⟩
    funext i
    change a (chart n (separator i))=x i
    have unseen : chart n (separator i)∉(List.finRange (prepared n).names.length).take (hidden n) := by
      simp [key_iff]
    simpa using fixed _ unseen
  · rintro ⟨a,fixed,yes⟩
    refine ⟨a ∘ (chart n).symm,?_,?_⟩
    · intro j unseen
      obtain ⟨i,rfl⟩ := separator_of_ge j (by simpa [key_iff] using unseen)
      simpa [common] using congrFun fixed i
    · simpa [Function.comp_def] using yes

def slice (F : CNF (Fin (prepared n).names.length)) : CNF (Fin n) :=
  ProjectionRun.slice (F.relabel (chart n).symm)

theorem slice_eval (F : CNF (Fin (prepared n).names.length)) (x : Fin n→Bool) :
    (slice F).eval x=F.eval (ProjectionRun.visible x ∘ (chart n).symm) := by
  rw [slice,ProjectionRun.slice_eval,CNF.eval_relabel]

def publicList (cap : Option ℕ) (n : ℕ) : Frontier (Fin n) := (actual cap n).map slice

theorem public_exact (cap : Option ℕ) (n : ℕ) (x : Fin n→Bool) :
    accepts (publicList cap n) x=total x := by
  simpa only [publicList,accepts,List.any_map,Function.comp_def,slice_eval] using actual_exact cap n x

theorem public_alternatives (cap : Option ℕ) (n : ℕ) :
    (publicList cap n).length=(actual cap n).length := List.length_map _

theorem public_rows (cap : Option ℕ) (n : ℕ) :
    ((publicList cap n).map List.length).sum≤((actual cap n).map List.length).sum := by
  let fs := actual cap n
  change ((fs.map slice).map List.length).sum≤(fs.map List.length).sum
  induction fs with
  | nil => rfl
  | cons F fs ih =>
    have le : (slice F).length≤F.length := by
      simpa only [slice,CNF.relabel,List.length_map] using ProjectionRun.slice_length (F.relabel (chart n).symm)
    exact Nat.add_le_add le ih

theorem public_width (cap : Option ℕ) (n : ℕ)
    (small : ∀F∈actual cap n,∀c∈F,c.length≤w) : ∀F∈publicList cap n,∀c∈F,c.length≤w := by
  intro G member d hd
  obtain ⟨F,mF,rfl⟩ := List.mem_map.mp member
  obtain ⟨c,mc,hit⟩ := List.mem_filterMap.mp hd
  obtain ⟨c',mc',rfl⟩ := List.mem_map.mp mc
  apply (ProjectionRun.sliceRow_length _ _ hit).trans
  simpa [CNF.Clause.relabel] using small F mF c' mc'

end PhysicalPnp.ClauseFrontier.DefaultOrder
