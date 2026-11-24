import PhysicalPnp.VerifierMaskHornSharpDeletion

/-! The last unit rows make the dense parser use exactly the original
coordinate order. The sharp deletion parameter therefore survives the
ordinary binary spelling and packing of the public input. -/
namespace PhysicalPnp.VerifierMaskHornSharp

open Std.Sat FixedSearch
open VerifierMaskHornGraph (edges Covers)
open VerifierMaskHornRecovery (HornAfter)
open private extras from PhysicalPnp.VerifierMaskHornGraphExcess

theorem model_iff (m : ℕ) : (∃a,(formula m).eval a=true) ↔ 0<m := by
  constructor
  · rintro ⟨a,yes⟩
    by_contra! notPos
    have z : m=0 := by omega
    subst m
    have empty := List.all_eq_true.mp yes _ (show wide 0∈formula 0 from
      List.mem_append_left _ (List.mem_cons_self ..))
    exact Bool.noConfusion (show false=true from empty)
  · exact fun pos=>⟨_,satisfied m pos⟩

theorem file_sat_iff (m : ℕ) : HistoryCNF.binarySATLanguage (file m)=true ↔ 0<m :=
  (HistoryCNF.binarySATLanguage_correct _).trans ((HistoryCNF.serialize_sat_iff _).trans (model_iff m))

/-- The only coordinate change in the parser's dense record is the cast
from n to the length of the list [0,...,n−1]. -/
theorem observe_dense (F : CNF (Fin n)) (P : (k : ℕ) → CNF (Fin k) → Prop) :
    P (List.range n).length (Padded.dense F) ↔ P n F := by
  have cast_rule {k : ℕ} (h : n=k) : P k (F.relabel (Fin.cast h)) ↔ P n F := by
    cases h
    rw [Fin.cast_refl,CNF.relabel_id]
  exact cast_rule List.length_range.symm

theorem packed_deletion_budget (m k : ℕ) :
    (∃D o,D.card≤k ∧ HornAfter (Padded.dense (formula m)) D o) ↔ m-1≤k :=
  (observe_dense (formula m) (fun _ F=>∃D o,D.card≤k ∧ HornAfter F D o)).trans (deletion_budget m k)

theorem packed_signed_budget (m k : ℕ) :
    (∃C,Covers (edges (Padded.dense (formula m))) C ∧ C.card≤(List.range (m+1)).length+k) ↔ m-1≤k :=
  (observe_dense (formula m) (fun v F=>∃C,Covers (edges F) C ∧ C.card≤v+k)).trans (signed_budget m k)

/-- The attaining deletion removes the tail of the listed Z sites. -/
theorem deletion_sites (m : ℕ) : deletion m=(sites m).tail.toFinset := by
  have w : extras (fun _ : Fin (m+1)=>true) (wide m)=(sites m).tail := by
    have keep : (wide m).filter (fun l=>l.2 == true)=wide m := by
      apply List.filter_eq_self.mpr
      intro l hl
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hl
      rfl
    rw [extras,keep,wide]
    have tail (xs : List (Fin (m+1))) :
        ((xs.map (fun i=>(i,true))).tail.map Prod.fst)=xs.tail := by
      cases xs <;> simp [List.map_map,Function.comp_def]
    exact tail _
  have empty (xs : List (Fin (m+1))) : xs.flatMap (fun _=>[] : Fin (m+1)→List (Fin (m+1)))=[] := by
    induction xs <;> simp_all
  simp [deletion,VerifierMaskHornGraph.dropped,formula,body,Padded.units,List.flatMap_append,List.flatMap_map,
    Function.comp_def,w,empty,show ∀i : Fin (m+1),extras (fun _=>true) (guardRow i)=[] from fun _=>rfl,
    show ∀i : Fin (m+1),extras (fun _=>true) [(i,true)]=[] from fun _=>rfl]

theorem shapes (m : ℕ) : (formula m).map List.length=
    m::(List.replicate m 3++List.replicate (m+1) 1) := by
  simp [formula,body,wide,guardRow,Padded.units,List.map_map,Function.comp_def]

theorem records_eq (m : ℕ) : LocalCNF.records (formula m)=7*m+3 := by
  change ((formula m).map (fun c=>1+c.length)).sum=_
  have re : (formula m).map (fun c=>1+c.length) = ((formula m).map List.length).map (fun t=>1+t) := by
    simp [List.map_map,Function.comp_def]
  rw [re,shapes]
  simp [List.sum_replicate]
  omega

theorem file_length (m : ℕ) : (file m).length≤1+(2*(m+1).size+3)*(7*m+3) := by
  simpa only [file,records_eq] using HistoryCNF.serialize_length (formula m)

end PhysicalPnp.VerifierMaskHornSharp
