import PhysicalPnp.WiringSATTriples
import Mathlib.Data.List.Dedup

/-! Row arity, coverage, exact record counts, and contiguous public addresses
for the positive exact-one compiler. The directory traverses printed ports. -/

namespace PhysicalPnp.WiringSATTriples

open LocalReferenceSpin (Formula Occ literal allOccurrences literalCount)
open SharingCircle (Triple)
open WiringResidue (Wiring move)
open private sum_clause_lengths occurrences_length from PhysicalPnp.LocalReferenceSpin

theorem stages_length (F : Formula n) : (stages F).length=literalCount F+F.length := by
  simp only [stages,List.length_flatMap]
  rw [←List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  simp [Finset.sum_add_distrib,sum_clause_lengths,Function.comp_def,literalCount]

theorem sites_count (F : Formula n) : Fintype.card (Site F)=4+2*n+2*F.length+5*literalCount F := by
  have gs : Fintype.card (Occ F)=literalCount F := by
    simp only [Occ,Fintype.card_sigma,Fintype.card_fin,sum_clause_lengths]
  have accs : Fintype.card (LocalReferenceSpin.Acc F)=literalCount F+F.length := by
    simp [LocalReferenceSpin.Acc,Fintype.card_sigma,Finset.sum_add_distrib,sum_clause_lengths,literalCount]
  simp only [Site,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,gs,accs]
  omega

theorem flat_length (f : α→List β) (k : ℕ) (fixed_ : ∀a,(f a).length=k) (xs : List α) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp [fixed_,ih,Nat.add_mul,Nat.add_comm]

theorem rows_count (F : Formula n) : (compile F).length=3+n+3*F.length+4*literalCount F := by
  simp only [compile,List.length_append,List.length_map,List.length_finRange,stages_length,
    flat_length (pins F) 2 (fun _=>rfl),flat_length (gate F) 3 (fun _=>rfl),occurrences_length]
  rw [show (anchors F).length=3 from rfl]; omega

theorem proper (F : Formula n) : ∀t∈compile F,t.sites.Nodup := by
  simp only [compile,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_finRange,stage_mem,occurrence_mem,true_implies]
  simp [anchors,dataPair,stagePair,pins,gate,Triple.sites,fixed,data,stage,aux]

theorem used (F : Formula n) (s : Site F) : ∃t∈compile F,s∈t.sites := by
  have anchor (t) (h : t∈anchors F) : t∈compile F := by simp [compile,h]
  have input (i) : dataPair F i∈compile F := by simp [compile]
  have state_ (p) : stagePair F p∈compile F := by simp [compile]
  have helper (g t) (h : t∈gate F g) : t∈compile F := by
    apply List.mem_append_right; exact List.mem_flatMap.mpr ⟨g,occurrence_mem F g,h⟩
  rcases s with i | (⟨i,b⟩ | (⟨p,b⟩ | ⟨g,j⟩))
  · have a := anchor ⟨fixed F 0,fixed F 1,fixed F 2⟩ (by simp [anchors])
    have b := anchor ⟨fixed F 0,fixed F 1,fixed F 3⟩ (by simp [anchors])
    fin_cases i
    · exact ⟨_,a,by simp [Triple.sites,fixed]⟩
    · exact ⟨_,a,by simp [Triple.sites,fixed]⟩
    · exact ⟨_,a,by simp [Triple.sites,fixed]⟩
    · exact ⟨_,b,by simp [Triple.sites,fixed]⟩
  · exact ⟨_,input i,by cases b <;> simp [dataPair,Triple.sites,data]⟩
  · exact ⟨_,state_ p,by cases b <;> simp [stagePair,Triple.sites,stage]⟩
  · have a := helper g ⟨aux F g 0,aux F g 1,data F (literal F g).1 (!(literal F g).2)⟩
          (by simp [gate])
    have b := helper g ⟨aux F g 1,stage F (before g) false,aux F g 2⟩ (by simp [gate])
    fin_cases j
    · exact ⟨_,a,by simp [Triple.sites,aux]⟩
    · exact ⟨_,a,by simp [Triple.sites,aux]⟩
    · exact ⟨_,b,by simp [Triple.sites,aux]⟩

def directory (ts : Wiring α) [DecidableEq α] : List α := (ts.flatMap Triple.sites).dedup

theorem listed (F : Formula n) (s : Site F) : s∈directory (compile F) :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr (used F s))

private def labelEquiv [DecidableEq α] (ts : Wiring α) (cover : ∀v,v∈directory ts) :
    α ≃ Fin (directory ts).length where
  toFun s := ⟨_,List.idxOf_lt_length_iff.mpr (cover s)⟩
  invFun := (directory ts).get
  left_inv s := List.idxOf_get (List.idxOf_lt_length_iff.mpr (cover s))
  right_inv i := Fin.ext (List.idxOf_getElem (List.nodup_dedup _) i.val i.isLt)

def numbering (F : Formula n) := labelEquiv (compile F) (listed F)

theorem directory_length (F : Formula n) :
    (directory (compile F)).length=4+2*n+2*F.length+5*literalCount F := by
  rw [←sites_count, Fintype.card_congr (numbering F),Fintype.card_fin]

/-- Compute the directory once before looking up the three names of each row. -/
def dense [DecidableEq α] (ts : Wiring α) : Wiring ℕ :=
  let keys := directory ts
  ts.map (move keys.idxOf)

private def bounded [DecidableEq α] (ts : Wiring α) (cover : ∀v,v∈directory ts) :
    Wiring (Fin (directory ts).length) :=
  let keys := directory ts
  ts.map (move (fun v => ⟨keys.idxOf v,List.idxOf_lt_length_iff.mpr (cover v)⟩))

def numbered (F : Formula n) := bounded (compile F) (listed F)

private theorem dense_bounded [DecidableEq α] (ts : Wiring α) (cover : ∀v,v∈directory ts) :
    dense ts=(bounded ts cover).map (move Fin.val) := by
  simp only [dense,bounded,List.map_map]; rfl

theorem dense_eq (F : Formula n) : dense (compile F)=(numbered F).map (move Fin.val) :=
  dense_bounded _ _

theorem check_map (ts : Wiring α) (f : α→β) (y : β→Bool) :
    Checks (ts.map (move f)) y ↔ Checks ts (y ∘ f) := by
  simp only [Checks,List.forall_mem_map,WiringResidue.move_holds]

theorem map_feasible (ts : Wiring α) (f : α→β) (inj : Function.Injective f) :
    (∃y,Checks (ts.map (move f)) y) ↔ ∃x,Checks ts x := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(check_map ..).mp hy⟩
  · rintro ⟨x,hx⟩
    refine ⟨Function.extend f x (fun _=>false),(check_map ..).mpr ?_⟩
    have restore : (Function.extend f x (fun _=>false)) ∘ f=x := funext fun i => inj.extend_apply _ _ i
    rw [restore]
    exact hx

theorem numbered_feasible (F : Formula n) : (∃y,Checks (numbered F) y) ↔ ∃x,F.eval x=true :=
  (map_feasible (compile F) (numbering F) (numbering F).injective).trans (feasible F)

theorem dense_feasible (F : Formula n) : (∃y,Checks (dense (compile F)) y) ↔ ∃x,F.eval x=true := by
  rw [dense_eq,map_feasible _ Fin.val Fin.val_injective,numbered_feasible]

theorem dense_proper (F : Formula n) : ∀t∈dense (compile F),t.sites.Nodup := by
  intro t ht
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp ht
  let f : Site F→ℕ := Fin.val ∘ numbering F
  change (u.sites.map f).Nodup
  exact (proper F u mem).map (Fin.val_injective.comp (numbering F).injective)

theorem dense_used (F : Formula n) (i : ℕ) :
    (∃t∈dense (compile F),i∈t.sites) ↔ i<(directory (compile F)).length := by
  let e := numbering F
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    change i∈u.sites.map (fun v => (e v).val) at h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact (e v).isLt
  · intro h
    let v := e.symm ⟨i,h⟩
    obtain ⟨t,ht,hv⟩ := used F v
    refine ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
    change i∈t.sites.map (fun v => (e v).val)
    exact List.mem_map.mpr ⟨v,hv,congrArg Fin.val (e.apply_symm_apply _)⟩

end PhysicalPnp.WiringSATTriples
