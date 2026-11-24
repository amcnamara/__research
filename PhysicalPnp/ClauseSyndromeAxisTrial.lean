import PhysicalPnp.ClauseSyndromeAxisFlow
import Mathlib.Data.List.NodupEquivFin

/-! An indexed maximum-flow trial on the requested coordinates of an actual
axis board. The adjacency matrix is built once for each trial. -/
namespace PhysicalPnp.ClauseSyndrome.Axis

def requests (t : Signal r) := (List.finRange r).filter (fun i=>i∈t)

def numbering (t : Signal r) : Fin (requests t).length ≃ ↥t :=
  ((List.nodup_finRange r).filter _ |>.getEquiv (requests t)).trans
    (Equiv.subtypeEquivRight (fun i=>by simp [requests]))

@[simp] theorem numbering_apply (t : Signal r) (i : Fin (requests t).length) :
    ((numbering t i) : Fin r)=(requests t).get i := rfl

def incidence (cs : List (Cell r)) (t : Signal r) : Vector (Vector Bool cs.length) (requests t).length :=
  let targets := (requests t).toArray
  let cells := cs.toArray
  Vector.ofFn (fun i=>Vector.ofFn (fun j=>
    decide (Offers (cells[j.val]'(by simp [cells])) (targets[i.val]'(by simp [targets])))))

def atCell (a : Vector (Vector Bool m) d) (i : Fin d) (j : Fin m) := (a.get i).get j

@[simp] theorem incidence_iff (cs : List (Cell r)) (t : Signal r) (i j) :
    atCell (incidence cs t) i j=true ↔ Offers (cs.get j) (numbering t i).val := by
  simp [atCell,incidence,Vector.get]

structure Measured (α : Type*) where
  value : α
  trials : ℕ
  probes : ℕ

def fit (cs : List (Cell r)) (t : Signal r) : Measured Bool :=
  let a := incidence cs t
  let f := Flow.report (atCell a)
  ⟨decide ((requests t).length≤f.value),1,f.edgeProbes+f.pathProbes⟩

theorem fit_matching (cs : List (Cell r)) (t : Signal r) : (fit cs t).value=true ↔ Represents cs t := by
  change Flow.test (atCell (incidence cs t))=true ↔ _
  rw [Flow.test_iff]
  unfold Flow.cone
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  let e := numbering t
  have adj (i j) : j∈Flow.select (atCell (incidence cs t) i) ↔ Offers (cs.get j) (e i).val := by
    simpa only [Flow.select,Finset.mem_filter,Finset.mem_univ,true_and] using incidence_iff cs t i j
  constructor
  · rintro ⟨f,inject,good⟩
    refine ⟨f∘e.symm,inject.comp e.symm.injective,fun v=>?_⟩
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using (adj _ _).mp (good (e.symm v))
  · rintro ⟨f,inject,good⟩
    exact ⟨f∘e,inject.comp e.injective,fun i=>(adj _ _).mpr (good (e i))⟩

theorem fit_iff (cs : List (Cell r)) (axes : Aligned cs) (t : Signal r) :
    (fit cs t).value=true ↔ t∈outputs cs := (fit_matching cs t).trans (matching_iff cs axes t).symm

def probeCap (r m : ℕ) := (Flow.edges r m+1)*(Flow.vertices r m*Flow.edges r m)+
  Flow.edges r m*(Flow.edges r m*Flow.edges r m)

theorem cap_mono {a r m M : ℕ} (ha : a≤r) (hm : m≤M) : probeCap a m≤probeCap r M := by
  unfold probeCap Flow.vertices Flow.edges
  gcongr

theorem fit_probes (cs : List (Cell r)) (t : Signal r) : (fit cs t).probes≤probeCap r cs.length :=
  (Flow.probes (atCell (incidence cs t))).trans (cap_mono
    ((List.length_filter_le ..).trans_eq List.length_finRange) le_rfl)

end PhysicalPnp.ClauseSyndrome.Axis
