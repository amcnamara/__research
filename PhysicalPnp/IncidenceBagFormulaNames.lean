import PhysicalPnp.IncidenceBagFormulaMount
import Mathlib.Data.Nat.Size

namespace PhysicalPnp.IncidenceBag.Formula.Setup

open Std.Sat
open Work (Term)
open private freshName from PhysicalPnp.IncidenceBagFormulaMount

def nameAt (names : Array ℕ) (i : ℕ) : ℕ := names[i]?.getD 0

noncomputable def proposal (t : Term 0 0) (names : Array ℕ) : Chart :=
  ⟨Work.tree t,Vector.ofFn (fun i=>nameAt names i.val)⟩

theorem proposal_names (t : Term 0 0) (names : Array ℕ) (size : names.size=slots t) :
    (proposal t names).names.toList=names.toList := by
  apply List.ext_getElem
  · simp [proposal,size,slots_eq]
  · intro i hi hj
    have room:i<names.size:=by simpa using hj
    simp [proposal,nameAt,room]

def emptyNames : Vector ℕ 0 := Vector.ofFn Fin.elim0

def generated (t : Term 0 0) (names : Array ℕ) := (emit (nameAt names) t emptyNames 0).closed

theorem generated_eq (t : Term 0 0) (names : Array ℕ) : generated t names=chartFormula (proposal t names) := by
  have h:=congrArg Fragment.closed (emit_exact (nameAt names) t emptyNames 0)
  change generated t names=(fragment (Work.tree t) emptyNames.get (freshName (nameAt names) 0 (Work.tree t))).closed at h
  rw [h]
  have live : emptyNames.get=(Fin.elim0 : Fin 0→ℕ) := Subsingleton.elim ..
  have fresh : freshName (nameAt names) 0 (Work.tree t)=(proposal t names).names.get∘index (Work.tree t) := by
    funext i; simp [proposal,freshName,Function.comp_def,Vector.get]
  rw [live,fresh]; rfl

private def Safe (P : A→Prop) (f : Fragment A c) : Prop :=
  (∀d∈f.closed,∀l∈d,P l.1) ∧ ∀j,∀l∈f.active j,P l.1

private theorem fragment_safe (P : A→Prop) (t : Tree v c) (names : Fin v→A) (fresh : Hidden t→A)
    (live : ∀i,P (names i)) (privateKeys : ∀i,P (fresh i)) : Safe P (fragment t names fresh) := by
  induction t with
  | leaf=>exact ⟨by simp [fragment],fun j=>j.elim0⟩
  | newVar t ih=>exact ih _ _ (fun i=>live i.succ) privateKeys
  | newClause t ih=>
    obtain ⟨a,b⟩:=ih names fresh live privateKeys
    refine ⟨a,?_⟩
    intro j; cases j using Fin.cases with
    | zero=>simp [fragment]
    | succ i=>exact b i
  | literal i j sign t ih=>
    obtain ⟨a,b⟩:=ih names fresh live privateKeys
    refine ⟨a,?_⟩
    intro k l hl
    by_cases e:k=j
    · subst k; simp only [fragment,Function.update_self,List.mem_cons] at hl
      rcases hl with rfl|old
      · exact live i
      · exact b j l old
    · simpa only [fragment,Function.update_of_ne e] using (show l∈(fragment t names fresh).active k → P l.1 from b k l) (by simpa only [fragment,Function.update_of_ne e] using hl)
  | forgetVar t ih=>
    apply ih
    · intro i; cases i using Fin.cases with
      | zero=>exact privateKeys none
      | succ i=>exact live i
    · exact fun j=>privateKeys (some j)
  | forgetClause t ih=>
    obtain ⟨a,b⟩:=ih names fresh live privateKeys
    refine ⟨?_,fun j=>b j.succ⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|old
    · exact b 0
    · exact a d old
  | join l r il ir=>
    obtain ⟨al,bl⟩:=il names (fresh∘Sum.inl) live (fun i=>privateKeys (.inl i))
    obtain ⟨ar,br⟩:=ir names (fresh∘Sum.inr) live (fun i=>privateKeys (.inr i))
    refine ⟨fun d h=> (List.mem_append.mp h).elim (al d) (ar d),?_⟩
    intro j lit h
    exact (List.mem_append.mp h).elim (bl j lit) (br j lit)
  | permute σ τ t ih=>
    obtain ⟨a,b⟩:=ih (names∘σ.symm) fresh (fun i=>live _) privateKeys
    exact ⟨a,fun j=>b (τ j)⟩

/-- The cost of reading all binary digits in the separately supplied names. -/
def nameBits (names : Array ℕ) := (names.toList.map Nat.size).sum

private theorem size_mem (l : List ℕ) (x : ℕ) (h:x∈l) : x.size ≤ (l.map Nat.size).sum := by
  induction l with
  | nil=>simp at h
  | cons a l ih=>
    rcases List.mem_cons.mp h with rfl|old
    · simp
    · exact (ih old).trans (by simp)

theorem stored_name_bits (names : Array ℕ) (i : ℕ) : (nameAt names i).size ≤ nameBits names := by
  by_cases h:i<names.size
  · simp only [nameAt,Array.getElem?_eq_getElem h,Option.getD_some]
    apply size_mem
    exact List.getElem_mem (l:=names.toList) (n:=i) (by simpa using h)
  · have bound:names.size ≤ i:=by omega
    simp [nameAt,Array.getElem?_eq_none bound]

theorem emitted_name_bits (t : Term 0 0) (names : Array ℕ) (c : CNF.Clause ℕ) (l : ℕ×Bool)
    (row : c∈generated t names) (lit : l∈c) : l.1.size ≤ nameBits names := by
  rw [generated_eq] at row
  obtain ⟨ok,_⟩:=fragment_safe (fun k=>k.size≤nameBits names) (Work.tree t) (Fin.elim0 : Fin 0→ℕ)
    ((proposal t names).names.get∘index (Work.tree t)) (fun i=>i.elim0)
    (fun j=>by simpa [proposal,Vector.get,Function.comp_def] using stored_name_bits names ((index (Work.tree t) j).val))
  exact ok c row l lit

theorem raw_name_bits (x : Word) (F : CNF ℕ) (read : HistoryCNF.parse x=some F) (c : CNF.Clause ℕ)
    (l : ℕ×Bool) (row : c∈F) (lit : l∈c) : l.1.size ≤ x.length := by
  apply Nat.size_le.mpr
  exact SpectralRawFormula.name_bound x (SpectralRawFormula.pack F) (by simp [SpectralRawFormula.parse,read])
    l.1 (SpectralRawFormula.member F c l row lit)

end PhysicalPnp.IncidenceBag.Formula.Setup
