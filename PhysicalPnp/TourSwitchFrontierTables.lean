import PhysicalPnp.TourSwitchFrontier
import PhysicalPnp.TourSwitchBasisData
import Mathlib.Data.List.Sublists

/-! Dense output-row/input-column transfer tables. Only the current boundary
and the freshly introduced names are enumerated. Extra entries of the common
dimension are zero. -/
namespace PhysicalPnp.TourSwitchFrontier
open TourSwitchBasis (K Vec Layer Operator apply dot follow)

def states (s : Region n) : List (Region n) :=
  (s.sort (·≤·)).sublists.map List.toFinset

@[simp] theorem states_length (s : Region n) : (states s).length=2^s.card := by
  simp [states,List.length_sublists]

theorem mem_states (u s : Region n) : u∈states s ↔ u⊆s := by
  simp only [states,List.mem_map,List.mem_sublists]
  constructor
  · rintro ⟨l,sub,rfl⟩ i hi
    simpa using sub.subset (List.mem_toFinset.mp hi)
  · intro sub
    refine ⟨(s.sort (·≤·)).filter (fun i=>decide (i∈u)),List.filter_sublist,?_⟩
    ext i
    simp only [List.mem_toFinset,List.mem_filter,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨And.right,fun hi=>⟨sub hi,hi⟩⟩

@[simp] theorem states_empty : states (∅ : Region n)=[∅] := by simp [states]

def entry (old : Array (Region n)) (dest : List (Region n)) (carry : Region n)
    (hidden : Finset (Region n)) (g : Group n) (b : Bool) (i j : Fin d) : K :=
  match old[j.val]? with
  | none => 0
  | some u => ∑t∈hidden, if i.val=dest.idxOf ((u∪t)∩carry) then g.weight b (u∪t) else 0

def operator (old : Array (Region n)) (dest : List (Region n)) (carry : Region n)
    (hidden : Finset (Region n)) (g : Group n) (b : Bool) : Operator d :=
  Vector.ofFn (fun i=>Vector.ofFn (fun j=>entry old dest carry hidden g b i j))

def layer (d : ℕ) (past : Region n) (g : Group n) (gs : List (Group n)) : Layer d :=
  let old := (states (live past (g::gs))).toArray
  let carry := live (past∪g.scope) gs
  let dest := states carry
  let hidden := (fresh past g).powerset
  let lo := operator old dest carry hidden g false
  let hi := operator old dest carry hidden g true
  fun b=>if b then hi else lo

theorem layer_get (d : ℕ) (past : Region n) (g : Group n) (gs : List (Group n)) (b : Bool) (i j : Fin d) :
    ((layer d past g gs b).get i).get j =
      entry (states (live past (g::gs))).toArray (states (live (past∪g.scope) gs))
        (live (past∪g.scope) gs) (fresh past g).powerset g b i j := by
  cases b <;> simp [layer,operator,Vector.get]

def layersFrom (d : ℕ) (past : Region n) : List (Group n) → List (Layer d)
  | [] => []
  | g::gs => layer d past g gs :: layersFrom d (past∪g.scope) gs

def dimension (gs : List (Group n)) := 2^width gs

def layers (gs : List (Group n)) : List (Layer (dimension gs)) := layersFrom _ ∅ gs

def unit (d : ℕ) : Vec d := Vector.ofFn (fun i=>if i.val=0 then 1 else 0)

private def response (past : Region n) (steps : List (Group n × Bool)) (j : Fin d) : K :=
  match (states (live past (steps.map Prod.fst)))[j.val]? with
  | none => 0
  | some u => completion past steps u

private theorem response_code (past : Region n) (steps : List (Group n × Bool)) (V : Region n)
    (dest : V=live past (steps.map Prod.fst)) (u : Region n) (hu : u⊆V) (j : Fin d)
    (index : j.val=(states V).idxOf u) : response past steps j=completion past steps u := by
  subst V
  simp only [response,index,List.getElem?_idxOf ((mem_states ..).mpr hu)]

private theorem response_nil (past : Region n) (j : Fin d) : response past [] j=(unit d).get j := by
  simp only [response,List.map_nil,live,sites,Finset.inter_empty,states_empty]
  by_cases hj : j.val=0
  · simp [hj,completion_nil,unit,Vector.get]
  · have out : ([∅] : List (Region n))[j.val]?=none := List.getElem?_eq_none (by simp; omega)
    simp [out,unit,Vector.get,hj]

private theorem contraction (past : Region n) (g : Group n) (b : Bool)
    (steps : List (Group n × Bool)) {w : ℕ} (room : widthFrom past (g::steps.map Prod.fst)≤w)
    (j : Fin (2^w)) :
    (∑i : Fin (2^w), response (past∪g.scope) steps i *
      ((layer (2^w) past g (steps.map Prod.fst) b).get i).get j) = response past ((g,b)::steps) j := by
  let gs:=steps.map Prod.fst
  let U:=live past (g::gs)
  let V:=live (past∪g.scope) gs
  have size : V.card≤w := (live_width _ _).trans ((Nat.le_max_right ..).trans room)
  simp only [layer_get,entry,List.getElem?_toArray]
  change (∑ i : Fin (2^w),response (past∪g.scope) steps i *
    (match (states U)[j.val]? with
     | none => 0
     | some u => ∑t∈(fresh past g).powerset,
         if i.val=(states V).idxOf ((u∪t)∩V) then g.weight b (u∪t) else 0)) =
    (match (states U)[j.val]? with | none=>0 | some u=>completion past ((g,b)::steps) u)
  cases hit : (states U)[j.val]? with
  | none => simp
  | some u =>
    have valid := (mem_states u U).mp (List.mem_of_getElem? hit)
    dsimp only
    rw [completion_cons past g b steps u valid]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    let z:=(u∪t)∩V
    have mem := (mem_states z V).mpr Finset.inter_subset_right
    have limit : (states V).length≤2^w := by rw [states_length]; exact Nat.pow_le_pow_right (by decide) size
    let k : Fin (2^w) := ⟨(states V).idxOf z,(List.idxOf_lt_length_iff.mpr mem).trans_le limit⟩
    have eqidx (i : Fin (2^w)) : i.val=(states V).idxOf z ↔ k=i := by
      change i.val=k.val ↔ k=i; rw [Fin.ext_iff,eq_comm]
    change (∑ i : Fin (2^w),_ * (if i.val=(states V).idxOf z then _ else _)) =
      g.weight b (u∪t)*completion (past∪g.scope) steps z
    simp only [eqidx,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [response_code _ _ V rfl z Finset.inter_subset_right k rfl,mul_comm]

private theorem follow_response (past : Region n) (steps : List (Group n × Bool))
    {w : ℕ} (room : widthFrom past (steps.map Prod.fst)≤w) (v : Vec (2^w)) :
    (follow v (layersFrom (2^w) past (steps.map Prod.fst)) (steps.map Prod.snd)).map (dot (unit _)) =
      some (∑j,response past steps j*v.get j) := by
  induction steps generalizing past v with
  | nil => simp [layersFrom,follow,dot,response_nil]
  | cons step steps ih =>
    rcases step with ⟨g,b⟩
    simp only [List.map_cons,layersFrom,follow]
    rw [ih _ ((Nat.le_max_right ..).trans room)]
    congr 1
    simp only [TourSwitchBasis.apply_get,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [←contraction past g b steps room j,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The scalar read from the actual dense matrices is the parity of all
root-fixed colorings of the names present in the group list. -/
theorem transfer (steps : List (Group n × Bool)) :
    (follow (unit _) (layers (steps.map Prod.fst)) (steps.map Prod.snd)).map (dot (unit _)) =
      some (∑x∈(sites (steps.map Prod.fst)).powerset,product steps x) := by
  unfold layers dimension width
  rw [follow_response ∅ steps (le_refl _)]
  congr 1
  let w:=width (steps.map Prod.fst)
  let k : Fin (2^w) := ⟨0,by positivity⟩
  have idx (i : Fin (2^w)) : i.val=0 ↔ k=i := by change i.val=k.val ↔ k=i; rw [Fin.ext_iff,eq_comm]
  change (∑j : Fin (2^w),response ∅ steps j*(unit _).get j)=_
  simp only [unit,Vector.get,Vector.getElem_ofFn,idx,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  simp [response,live,k,completion]

end PhysicalPnp.TourSwitchFrontier
