import PhysicalPnp.ClauseFrontierAffineMixed
import PhysicalPnp.ClauseFrontierCubes
import Mathlib.Data.List.ProdSigma

/-! Eight addressed copies of a hub and its mutually disjoint first-false
events. The last leaf is absent only at the all-true address on the YES
formula. The public clauses are ordered leaves first, hubs last. -/
namespace PhysicalPnp.ClauseFrontierForestControl

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (scope)
open scoped BigOperators

abbrev Bank := Fin 3→Bool
abbrev Data (n : ℕ) := Fin (n+1)→Bool
abbrev width (n : ℕ) := 4+(n+1)
abbrev Bits (n : ℕ) := Fin (width n)→Bool
abbrev Leaf (n : ℕ) := Bank × Option (Fin (n+1))
abbrev Label (n : ℕ) := Leaf n ⊕ Bank

def numbering (n : ℕ) : Fin 4 ⊕ Fin (n+1) ≃ Fin (width n) := finSumFinEquiv
def addr (n : ℕ) (j : Fin 3) := numbering n (.inl j.castSucc)
def gate (n : ℕ) := numbering n (.inl (Fin.last 3))
def data (i : Fin (n+1)) := numbering n (.inr i)
def bank (x : Bits n) : Bank := fun i=>x (addr n i)
def bits (x : Bits n) : Data n := fun i=>x (data i)
def bright : Bank := fun _=>true
def allOn (n : ℕ) : Bits n := fun _=>true

/-- In the YES instance only the all-true word in the bright bank lacks
a leaf. Hub failure remains possible on that word if the guard is false. -/
def allowed (yes : Bool) (l : Leaf n) : Bool :=
  !(yes && (l.1 == bright) && l.2.isNone)

def codes (n : ℕ) : List (Option (Fin (n+1))) := (List.finRange (n+1)).map some ++ [none]
def leaves (n : ℕ) (yes : Bool) : List (Leaf n) :=
  ((Transmission.assignments 3).product (codes n)).filter (allowed yes)

def ids (n : ℕ) (yes : Bool) : List (Label n) :=
  (leaves n yes).map Sum.inl ++ (Transmission.assignments 3).map Sum.inr

def header (n : ℕ) (w : Bank) : CNF.Clause (Fin (width n)) :=
  (List.finRange 3).map fun i=>(addr n i,!w i)

def earlier (n : ℕ) (i : Option (Fin (n+1))) : List (Fin (n+1)) :=
  (List.finRange (n+1)).filter fun j=>i.elim true (fun k=>decide (j<k))

def payload (n : ℕ) (i : Option (Fin (n+1))) : CNF.Clause (Fin (width n)) :=
  (earlier n i).map (fun j=>(data j,false)) ++ i.toList.map (fun k=>(data k,true))

def row (n : ℕ) : Label n → CNF.Clause (Fin (width n))
  | .inl (w,i) => header n w ++ payload n i
  | .inr w => header n w ++ [(gate n,true)]

def formula (n : ℕ) (yes : Bool) : Formula (width n) := (ids n yes).map (row n)

private theorem eval_false (c : CNF.Clause α) (x : α→Bool) :
    c.eval x=false ↔ ∀l∈c,x l.1≠l.2 := by
  simp only [CNF.Clause.eval,List.any_eq_false,beq_iff_eq]

private theorem eval_append_false (a b : CNF.Clause α) (x : α→Bool) :
    (a++b).eval x=false ↔ a.eval x=false ∧ b.eval x=false := by
  simp [CNF.Clause.eval]

theorem header_false (n : ℕ) (w : Bank) (x : Bits n) :
    (header n w).eval x=false ↔ bank x=w := by
  rw [eval_false]
  constructor
  · intro h; funext i
    have e:=h (addr n i,!w i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    change x (addr n i)≠!w i at e
    change x (addr n i)=w i
    cases t : w i <;> cases s : x (addr n i) <;> simp_all
  · intro eq l hl
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hl
    have bit:=congrFun eq i
    change x (addr n i)=w i at bit
    change x (addr n i)≠!w i
    rw [bit]
    cases w i <;> decide

/-- Position of the first false data bit, with none standing for the
all-true word. -/
def first {m : ℕ} (x : Fin m→Bool) : Option (Fin m) :=
  let bad:=Finset.univ.filter (fun i=>x i=false)
  if h:bad.Nonempty then some (bad.min' h) else none

theorem first_none {m : ℕ} (x : Fin m→Bool) : first x=none ↔ ∀i,x i=true := by
  unfold first
  dsimp only
  split
  · rename_i h
    obtain ⟨i,hi⟩:=h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
    simp only [reduceCtorEq,false_iff,not_forall]
    exact ⟨i,by simp [hi]⟩
  · rename_i h
    refine ⟨fun _ i=>?_,fun _=>rfl⟩
    cases val:x i with
    | true=>rfl
    | false=>exact (h ⟨i,by simp [val]⟩).elim

theorem first_some {m : ℕ} (x : Fin m→Bool) (i : Fin m) :
    first x=some i ↔ x i=false ∧ ∀j,j < i → x j=true := by
  let bad:=Finset.univ.filter (fun j=>x j=false)
  by_cases existsBad : bad.Nonempty
  · change (if h:bad.Nonempty then some (bad.min' h) else none)=some i ↔ _
    rw [dif_pos existsBad,Option.some.injEq]
    have member (j : Fin m) : j∈bad ↔ x j=false := by simp [bad]
    constructor
    · rintro rfl
      refine ⟨(member _).mp (bad.min'_mem _),?_⟩
      intro j before
      cases eq : x j with
      | true=>rfl
      | false=>exact (not_lt_of_ge (bad.min'_le j ((member j).mpr eq)) before).elim
    · rintro ⟨zero,prior⟩
      apply le_antisymm (bad.min'_le i ((member i).mpr zero))
      apply le_of_not_gt
      intro early
      have p:=prior _ early
      rw [(member _).mp (bad.min'_mem _)] at p
      contradiction
  · have none : first x=none := by
      change (if h:bad.Nonempty then some (bad.min' h) else none)=none
      rw [dif_neg existsBad]
    have all_:=(first_none x).mp none
    simp [none,all_]

theorem payload_false (n : ℕ) (i : Option (Fin (n+1))) (x : Bits n) :
    (payload n i).eval x=false ↔ first (bits x)=i := by
  have negs (js : List (Fin (n+1))) :
      CNF.Clause.eval x (js.map (fun j=>(data j,false)))=false ↔
        ∀ j∈js,x (data j)=true := by
    simp [CNF.Clause.eval,List.any_map,Function.comp_def,List.any_eq_false]
  cases i with
  | none=>
    simp [payload,negs,earlier,bits,first_none]
  | some i=>
    rw [payload,eval_append_false,negs,first_some]
    simp [earlier,CNF.Clause.eval,bits,and_comm]

@[simp] theorem leaf_false (n : ℕ) (w : Bank) (i : Option (Fin (n+1))) (x : Bits n) :
    (row n (.inl (w,i))).eval x=false ↔ bank x=w ∧ first (bits x)=i := by
  rw [row,eval_append_false,header_false,payload_false]

@[simp] theorem hub_false (n : ℕ) (w : Bank) (x : Bits n) :
    (row n (.inr w)).eval x=false ↔ bank x=w ∧ x (gate n)=false := by
  rw [row,eval_append_false,header_false]
  simp [CNF.Clause.eval]

@[simp] theorem mem_codes (i : Option (Fin (n+1))) : i∈codes n := by
  cases i <;> simp [codes]

@[simp] theorem mem_leaves (yes : Bool) (l : Leaf n) : l∈leaves n yes ↔ allowed yes l=true := by
  obtain ⟨w,i⟩:=l
  simp [leaves,List.mem_product,Transmission.mem_assignments]

@[simp] theorem mem_ids_leaf (yes : Bool) (l : Leaf n) :
    Sum.inl l∈ids n yes ↔ allowed yes l=true := by simp [ids]

@[simp] theorem mem_ids_hub (yes : Bool) (w : Bank) : Sum.inr w∈ids n yes := by
  simp [ids,Transmission.mem_assignments]

theorem model (n : ℕ) (yes : Bool) (x : Bits n) :
    (formula n yes).eval x=true ↔ yes=true ∧ x=allOn n := by
  change ((ids n yes).map (row n)).all _=true ↔ _
  rw [List.all_map,List.all_eq_true]
  constructor
  · intro h
    have gh := h (.inr (bank x)) (mem_ids_hub yes _)
    have guard : x (gate n)=true := by
      by_contra! z
      have bad := (hub_false n (bank x) x).mpr ⟨rfl,Bool.eq_false_iff.mpr z⟩
      change (row n (.inr (bank x))).eval x=true at gh
      rw [gh] at bad; contradiction
    let l : Leaf n:=(bank x,first (bits x))
    have off : allowed yes l=false := by
      cases ha : allowed yes l with
      | false=>rfl
      | true=>
        have hit:=h (.inl l) ((mem_ids_leaf yes l).mpr ha)
        have bad:=(leaf_false n (bank x) (first (bits x)) x).mpr ⟨rfl,rfl⟩
        change (row n (.inl (bank x,first (bits x)))).eval x=true at hit
        rw [hit] at bad; contradiction
    have facts : (yes=true ∧ bank x=bright) ∧ first (bits x)=none := by
      simpa [allowed,l] using off
    refine ⟨facts.1.1,?_⟩
    have allD:=(first_none _).mp facts.2
    funext i
    obtain ⟨side,rfl⟩:=(numbering n).surjective i
    cases side with
    | inr i=>exact allD i
    | inl i=>
      refine Fin.lastCases ?_ (fun j=>?_) i
      · exact guard
      · exact congrFun facts.1.2 j
  · rintro ⟨rfl,rfl⟩ id mem
    change (row n id).eval (allOn n)=true
    by_contra denied
    have bad:=Bool.eq_false_iff.mpr denied
    cases id with
    | inr w=>simp [hub_false,allOn] at bad
    | inl l=>
      obtain ⟨w,i⟩:=l
      rw [leaf_false] at bad
      obtain ⟨rfl,rfl⟩:=bad
      have off : first (bits (allOn n))=none := (first_none _).mpr (by simp [bits,allOn])
      have brightAt : bank (allOn n)=bright := rfl
      simpa [allowed,off,brightAt] using (mem_ids_leaf true _).mp mem

theorem model_count (n : ℕ) (yes : Bool) :
    (Finset.univ.filter (fun x=> (formula n yes).eval x)).card=if yes then 1 else 0 := by
  cases yes with
  | false=>simp [model]
  | true=>
    have same : (Finset.univ.filter (fun x=>(formula n true).eval x))={allOn n} := by
      ext x; simp [model]
    simp [same]

end PhysicalPnp.ClauseFrontierForestControl
