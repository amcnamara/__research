import PhysicalPnp.IncidenceBagFormulaSetup
import PhysicalPnp.ClauseLocalBlocksPack

/-! On a parsed word, the fallback opens all dense data sites and one clause
at a time. All public names go straight into an array in the parser's order.
No enumeration of Boolean assignments is used to build its chart. -/
namespace PhysicalPnp.IncidenceBag.Formula.Setup

open Std.Sat
open Work (Term Job)
open private freshName own lower from PhysicalPnp.IncidenceBagFormulaMount
open private no_private from PhysicalPnp.IncidenceBagFormulaWide

private theorem rows_count (f : CNF (Fin n)) : count (rows n f)=0 := by
  by_contra wrong
  exact no_private f ((index (rows n f)).symm ⟨0,by omega⟩)

private theorem close_count (n : ℕ) (t : Tree n c) : count (closeVars n t)=count t+n := by
  induction n with
  | zero=>simp [closeVars]
  | succ n ih=>rw [closeVars,ih]; change count t+1+n=_; omega

private theorem numbered_close (key : ℕ→ℕ) (n : ℕ) (t : Tree n c) :
    fragment (closeVars n t) Fin.elim0 (freshName key 0 (closeVars n t))=
      fragment t (fun j=>key (count t+j.val)) (freshName key 0 t) := by
  induction n with
  | zero=>congr 1; exact Subsingleton.elim ..
  | succ n ih=>
    change fragment (closeVars n (.forgetVar t)) Fin.elim0 (freshName key 0 (closeVars n (.forgetVar t)))=_
    rw [ih (.forgetVar t)]
    simp only [fragment,own,lower,Nat.zero_add]
    congr 1
    funext j
    induction j using Fin.cases with
    | zero=>simp [Fin.cons_zero]
    | succ i=>change key (count t+1+i.val)=key (count t+(i.val+1)); congr 1; omega

def fallbackTerm (p : SpectralRawFormula.Packed) : Term 0 0 := Work.store (wideTree p.formula)

theorem fallback_slots (p : SpectralRawFormula.Packed) : slots (fallbackTerm p)=p.names.length := by
  simp [slots_eq,fallbackTerm,wideTree,close_count,rows_count]

theorem fallback_formula (p : SpectralRawFormula.Packed) :
    generated (fallbackTerm p) p.names.toArray=p.formula.relabel p.names.get := by
  have e:=congrArg Fragment.closed (emit_exact (nameAt p.names.toArray) (fallbackTerm p) emptyNames 0)
  change generated (fallbackTerm p) p.names.toArray=_ at e
  rw [e,show emptyNames.get=(Fin.elim0 : Fin 0→ℕ) from Subsingleton.elim ..]
  have tr : Work.tree (fallbackTerm p)=wideTree p.formula := Work.tree_store _
  rw [tr]
  change (fragment (closeVars p.names.length (rows p.names.length p.formula)) Fin.elim0
    (freshName (nameAt p.names.toArray) 0 (closeVars p.names.length (rows p.names.length p.formula)))).closed=_
  rw [numbered_close (nameAt p.names.toArray) p.names.length (rows p.names.length p.formula),rows_count,rows_exact]
  simp only [Nat.zero_add]
  congr 1
  funext i
  simp [nameAt,i.isLt,List.get_eq_getElem]

theorem fallback_accepts (F : CNF ℕ) :
    let p:=SpectralRawFormula.pack F
    accepts (proposal (fallbackTerm p) p.names.toArray) F=true := by
  let p:=SpectralRawFormula.pack F
  apply (accepts_iff ..).mpr
  have same : p.names.toArray.size=slots (fallbackTerm p) := by simp [fallback_slots]
  refine ⟨?_,?_⟩
  · rw [proposal_names _ _ same,List.toList_toArray]
    exact List.nodup_dedup _
  · rw [←generated_eq,fallback_formula,SpectralRawFormula.restore]

/-- Building the source costs one syntax node per emitted instruction,
plus a second traversal to store the typed chart and a third to measure it.
The name vector is materialized from the parsed key list. -/
def construct (x : Word) : Job (Option (Term 0 0 × Array ℕ)) :=
  let parsed:=ClauseLocalBlocks.parsePacked x
  let L:=x.length
  let prep:=parsed.work*(L+1)+L+2
  match parsed.value with
  | none=>⟨none,prep⟩
  | some p=>
    let t:=fallbackTerm p
    ⟨some (t,p.names.toArray),prep+8*Work.nodes t+3*p.names.length+3⟩

theorem construct_value (x : Word) : (construct x).value=
    (SpectralRawFormula.parse x).map (fun p=>(fallbackTerm p,p.names.toArray)) := by
  cases raw:SpectralRawFormula.parse x <;> simp [construct,ClauseLocalBlocks.parsePacked_value,raw]

theorem construct_work (x : Word) : (construct x).work ≤ 35*(x.length+1)^4+30*(x.length+1) := by
  have prep:=Nat.mul_le_mul_right (x.length+1) (ClauseLocalBlocks.parsePacked_work x)
  rw [show 35*(x.length+1)^3*(x.length+1)=35*(x.length+1)^4 by ring] at prep
  cases raw:SpectralRawFormula.parse x with
  | none=>simp only [construct,ClauseLocalBlocks.parsePacked_value,raw]; omega
  | some p=>
    have keys:=(SpectralRawFormula.parameter_bounds x p raw).1
    have node:=raw_nodes x p raw
    have equal : Work.nodes (fallbackTerm p)=nodes (fromPacked p).tree := by
      simp [node_agreement,fallbackTerm,fromPacked,wide]
    simp only [construct,ClauseLocalBlocks.parsePacked_value,raw,equal]; omega

private theorem footprint_bound (t : Term v c) (W : ℕ) (small:Work.width t≤W) :
    footprint t ≤ (W+1)*Work.nodes t := by
  have here : v+c ≤ W := (Work.root_width t).trans small
  induction t with
  | leaf=>simp [footprint,Work.nodes]
  | join l r il ir=>
    simp only [Work.width,max_le_iff] at small
    have a:=il small.2.1 here
    have b:=ir small.2.2 here
    simp [footprint,Work.nodes,Nat.mul_add]; omega
  | newVar t ih | newClause t ih | literal _ _ _ t ih | forgetVar t ih | forgetClause t ih | permute _ _ t ih=>
    simp only [Work.width,max_le_iff] at small
    have a:=ih small.2 ((Work.root_width t).trans small.2)
    simp [footprint,Work.nodes,Nat.mul_add]; omega

private theorem all_width (n : ℕ) : Work.width (Work.store (allVars n)) ≤ n := by
  induction n with | zero=>simp [allVars,Work.store,Work.width] | succ n ih=>simp [allVars,Work.store,Work.width,Work.bagSize]; omega

private theorem insert_width (c : CNF.Clause (Fin n)) (t : Tree n 1) (small : Work.width (Work.store t)≤n+1) :
    Work.width (Work.store (insertLits c t))≤n+1 := by
  induction c with
  | nil=>exact small
  | cons l c ih=>
    change max (n+1) (Work.width (Work.store (insertLits c t)))≤n+1
    exact max_le le_rfl ih

private theorem rows_width (F : CNF (Fin n)) : Work.width (Work.store (rows n F))≤n+1 := by
  induction F with
  | nil=>exact (all_width n).trans (Nat.le_succ _)
  | cons c F ih=>
    change max (n+0) (Work.width (Work.store (insertLits c (.newClause (rows n F)))))≤n+1
    apply max_le (by omega) (insert_width ..)
    exact max_le le_rfl ih

private theorem close_width (t : Tree n c) (W : ℕ) (room:n+c≤W) (small:Work.width (Work.store t)≤W) :
    Work.width (Work.store (closeVars n t))≤W := by
  induction n with
  | zero=>exact small
  | succ n ih=>
    apply ih (.forgetVar t) (by omega)
    exact max_le (by simpa [Work.bagSize] using (show n+c≤W by omega)) small

theorem fallback_width (p : SpectralRawFormula.Packed) : Work.width (fallbackTerm p)≤p.names.length+1 :=
  close_width _ _ (by simp) (rows_width _)

theorem fallback_footprint (x : Word) (p : SpectralRawFormula.Packed) (raw : SpectralRawFormula.parse x=some p) :
    footprint (fallbackTerm p) ≤ (x.length+2)*(3*x.length+1) := by
  have fit:=footprint_bound _ _ (fallback_width p)
  have n:=(SpectralRawFormula.parameter_bounds x p raw).1
  have cnt:Work.nodes (fallbackTerm p) ≤ 3*x.length+1 := by
    simpa [node_agreement,fallbackTerm,fromPacked,wide] using raw_nodes x p raw
  exact fit.trans (Nat.mul_le_mul (by omega) cnt)

theorem fallback_name_bits (x : Word) (p : SpectralRawFormula.Packed) (raw : SpectralRawFormula.parse x=some p) :
    nameBits p.names.toArray ≤ x.length^2 := by
  have names:=fun v hv=>Nat.size_le.mpr (SpectralRawFormula.name_bound x p raw v hv)
  have list (l : List ℕ) (h:∀v∈l,v.size≤x.length) :
      (l.map Nat.size).sum ≤ l.length*x.length := by
    induction l with
    | nil=>simp
    | cons v l ih=>
      have a:=h v (by simp)
      have b:=ih (fun v hv=>h v (by simp [hv]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have n:=(SpectralRawFormula.parameter_bounds x p raw).1
  simpa [nameBits,pow_two] using (list p.names names).trans (Nat.mul_le_mul_right x.length n)

def fallbackExtent (L : ℕ) := L+(L+2)*(3*L+1)+L+L^2+2

theorem fallback_extent (x : Word) (p : SpectralRawFormula.Packed) (raw : SpectralRawFormula.parse x=some p) :
    extent x (fallbackTerm p) p.names.toArray≤fallbackExtent x.length := by
  have keys:=(SpectralRawFormula.parameter_bounds x p raw).1
  have slots:=fallback_footprint x p raw
  have digits:=fallback_name_bits x p raw
  simp only [extent,List.size_toArray,fallbackExtent]; omega

theorem constructed_check (x : Word) (F : CNF ℕ) (raw : HistoryCNF.parse x=some F) :
    let p:=SpectralRawFormula.pack F
    (validate x (fallbackTerm p) p.names.toArray).value=true := by
  apply (validate_iff ..).mpr
  exact ⟨by simp [fallback_slots],F,raw,fallback_accepts F⟩

/-- Revalidate the constructed chart against the same original word. -/
def defaultReport (x : Word) : Job (Option Bool) :=
  let init:=construct x
  match init.value with
  | none=>⟨none,init.work+1⟩
  | some (t,names)=>let out:=checkedReport x t names; ⟨out.value,init.work+out.work+1⟩

theorem default_value (x : Word) : (defaultReport x).value=
    (HistoryCNF.parse x).map (fun _=>HistoryCNF.binarySATLanguage x) := by
  cases raw:HistoryCNF.parse x with
  | none=>simp [defaultReport,construct_value,SpectralRawFormula.parse,raw]
  | some F=>
    let p:=SpectralRawFormula.pack F
    have checked:=constructed_check x F raw
    have result : (checkedReport x (fallbackTerm p) p.names.toArray).value=some (Work.read (fallbackTerm p)).value := by
      simp only [checkedReport,p,checked,if_true]
    have answer:=output_sound x _ _ _ result
    simp only [defaultReport,construct_value,SpectralRawFormula.parse,raw,Option.map_some]
    exact result.trans (congrArg some answer)

theorem fallback_setup_work (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p) :
    (construct x).work+(validate x (fallbackTerm p) p.names.toArray).work ≤
      35*(x.length+1)^4+30*(x.length+1)+1024*(fallbackExtent x.length+2)^5 := by
  apply Nat.add_le_add (construct_work x)
  exact (validate_work ..).trans ((setupBudget_mono (fallback_extent x p parsed)).trans (setupBudget_polynomial _))

/-- One full end-to-end bound from the unframed input, including the Boolean
table. The separate setup term remains polynomial when the fallback bag grows. -/
theorem default_work (x : Word) : (defaultReport x).work ≤
    35*(x.length+1)^4+30*(x.length+1)+1024*(fallbackExtent x.length+2)^5+
    (3*x.length+1)*(1425*(x.length+2)^3*2^(4*(x.length+1)))+20 := by
  have build:=construct_work x
  cases raw:SpectralRawFormula.parse x with
  | none=>
    have built : (construct x).value=none := by rw [construct_value,raw]; rfl
    simp only [defaultReport,built]; omega
  | some p=>
    have built : (construct x).value=some (fallbackTerm p,p.names.toArray) := by rw [construct_value,raw]; rfl
    have key:=(SpectralRawFormula.parameter_bounds x p raw).1
    have width:Work.width (fallbackTerm p)≤x.length+1:=(fallback_width p).trans (by omega)
    have len:Work.nodes (fallbackTerm p)≤3*x.length+1 := by
      simpa [node_agreement,fallbackTerm,fromPacked,wide] using raw_nodes x p raw
    have rate:Work.nodeCost (Work.width (fallbackTerm p))≤1425*(x.length+2)^3*2^(4*(x.length+1)) :=
      (Work.single_exponential _).trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1425 (Nat.pow_le_pow_left (by omega) 3))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 4 width)))
    have data:= (Work.read_work (fallbackTerm p)).trans (Nat.add_le_add_right (Nat.mul_le_mul len rate) 18)
    have setup:=fallback_setup_work x p raw
    cases ok:(validate x (fallbackTerm p) p.names.toArray).value <;>
      simp only [defaultReport,built,checkedReport,ok,Bool.false_eq_true,if_false,if_true] <;> omega

end PhysicalPnp.IncidenceBag.Formula.Setup
