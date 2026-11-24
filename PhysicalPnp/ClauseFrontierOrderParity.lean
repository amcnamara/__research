import PhysicalPnp.ClauseFrontierOrder
import PhysicalPnp.ClauseOverlapLadder
import PhysicalPnp.ClauseWalshClique

/-! All original data bits are free. Each unordered pair publishes its XOR
as one additional site, enforced by precisely four proper ternary clauses.
Every such clause has an assignment failing just that clause. -/
namespace PhysicalPnp.ClauseFrontierOrder.Parity
open Std.Sat
open IsingPatchNetwork (Increasing)
open ClauseOverlapLadder (Group)
abbrev Edge := Increasing
abbrev PairSite (v : ℕ) := Fin v ⊕ Edge v

def width (v : ℕ) := v + Fintype.card (Edge v)
def number (v : ℕ) : PairSite v ≃ Fin (width v) :=
  ((Equiv.refl _).sumCongr (Encodable.fintypeEquivFin (α:=Edge v))).trans finSumFinEquiv
def data (i : Fin v) := number v (.inl i)
def parity (e : Edge v) := number v (.inr e)
def group (e : Edge v) : Group (width v) := ⟨data e.val.1,data e.val.2,parity e,.xorEdge false⟩
def formula (v : ℕ) := ClauseOverlapLadder.compile ((ClauseWalshClique.edges v).map group)

@[simp] theorem data_inj (i j : Fin v) : data i=data j ↔ i=j := by simp [data]
@[simp] theorem parity_inj (e f : Edge v) : parity e=parity f ↔ e=f := by simp [parity]
@[simp] theorem data_ne_parity (i : Fin v) (e : Edge v) : data i≠parity e := by simp [data,parity]

theorem models (v : ℕ) (x : Fin (width v)→Bool) : (formula v).eval x=true ↔
    ∀e : Edge v,x (parity e)=(x (data e.val.1) ^^ x (data e.val.2)) := by
  rw [formula,ClauseOverlapLadder.compile_iff]
  constructor
  · intro h e
    simpa only [Group.Holds,group,ClauseOverlapLadder.Rule.output,ClauseOverlapLadder.next,Bool.xor_false]
      using h (group e) (List.mem_map_of_mem (ClauseWalshClique.mem_edges e))
  · intro h g mem
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    simpa only [Group.Holds,group,ClauseOverlapLadder.Rule.output,ClauseOverlapLadder.next,Bool.xor_false] using h e

def extend (d : Fin v→Bool) (i : Fin (width v)) :=
  Sum.elim d (fun e : Edge v => d e.val.1 ^^ d e.val.2) ((number v).symm i)

@[simp] theorem extend_data (d : Fin v→Bool) (i : Fin v) : extend d (data i)=d i := by simp [extend,data]
@[simp] theorem extend_parity (d : Fin v→Bool) (e : Edge v) :
    extend d (parity e)=(d e.val.1 ^^ d e.val.2) := by simp [extend,parity]

theorem extend_valid (d : Fin v→Bool) : (formula v).eval (extend d)=true := by
  apply (models ..).2; simp

theorem determined (v : ℕ) (x : Fin (width v)→Bool) : (formula v).eval x=true ↔ x=extend (x ∘ data) := by
  constructor
  · intro ok
    funext i
    obtain ⟨p,rfl⟩ := (number v).surjective i
    cases p with
    | inl i => exact (extend_data (x ∘ data) i).symm
    | inr e => exact ((models _ x).mp ok e).trans (extend_parity (x ∘ data) e).symm
  · intro eq
    rw [eq]
    exact extend_valid _

theorem all_false (v : ℕ) : (formula v).eval (fun _=>false)=true := (models ..).2 (fun _=>rfl)

theorem row_mem {c : CNF.Clause (Fin (width v))} : c∈formula v ↔
    ∃ e : Edge v,∃ a b : Bool,c=(group e).row a b := by
  simp only [formula,ClauseOverlapLadder.compile,List.flatMap_map,List.mem_flatMap,ClauseWalshClique.mem_edges,true_and]
  constructor
  · rintro ⟨e,h⟩
    change c∈[(group e).row false false, (group e).row false true,
      (group e).row true false,(group e).row true true] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h
    · exact ⟨e,false,false,h⟩
    · exact ⟨e,false,true,h⟩
    · exact ⟨e,true,false,h⟩
    · exact ⟨e,true,true,h⟩
  · rintro ⟨e,a,b,rfl⟩
    exact ⟨e,by cases a <;> cases b <;> simp [Group.emit]⟩

theorem proper (c : CNF.Clause (Fin (width v))) (mem : c∈formula v) :
    c.length=3 ∧ (c.map Prod.fst).Nodup := by
  obtain ⟨e,a,b,rfl⟩ := row_mem.mp mem
  simp [Group.row,group,e.property.ne]

private theorem row_fails (e : Edge v) (a b : Bool) (x : Fin (width v)→Bool) :
    ((group e).row a b).eval x=false ↔
      x (data e.val.1)=a ∧ x (data e.val.2)=b ∧ x (parity e)≠(a ^^ b) := by
  cases a <;> cases b <;> cases h : x (data e.val.1) <;> cases h' : x (data e.val.2) <;>
    cases h'' : x (parity e) <;>
    simp [CNF.Clause.eval,group,Group.row,ClauseOverlapLadder.Rule.output,ClauseOverlapLadder.next,h,h',h'']

theorem indispensable (e : Edge v) (a b : Bool) : ∃ x : Fin (width v)→Bool,∀ f p q,
    ((group f).row p q).eval x=false ↔ f=e ∧ p=a ∧ q=b := by
  let d (i : Fin v) := if i=e.val.1 then a else b
  let x := Function.update (extend d) (parity e) (!(a ^^ b))
  have dn (i : Fin v) : x (data i)=d i := by simp [x]
  have lo : d e.val.1=a := by simp [d]
  have hi : d e.val.2=b := by simp [d,e.property.ne']
  refine ⟨x,fun f p q=>?_⟩
  rw [row_fails,dn,dn]
  by_cases eq : f=e
  · subst f
    simp only [lo,hi,x,Function.update_self,not_false_eq_true,true_and]
    cases a <;> cases b <;> cases p <;> cases q <;> decide
  · have cell : x (parity f)=(d f.val.1 ^^ d f.val.2) := by simp [x,eq]
    rw [cell]
    constructor
    · rintro ⟨rfl,rfl,h⟩; exact (h rfl).elim
    · exact fun h=>(eq h.1).elim

theorem clause_count (v : ℕ) : (formula v).length=4*Fintype.card (Edge v) := by
  simp [formula,ClauseOverlapLadder.compile,Group.emit,List.length_flatMap,List.map_map,Function.comp_def,
    ClauseWalshClique.edges,List.sum_replicate,Edge,Nat.mul_comm]

theorem records (v : ℕ) : LocalCNF.records (formula v)=16*Fintype.card (Edge v) := by
  have rowsEq : ((formula v).map (fun c=>1+c.length))=(formula v).map (fun _=>4) :=
    List.map_congr_left (fun c hc=>by rw [(proper c hc).1])
  simp only [LocalCNF.records,rowsEq,List.map_const',List.sum_replicate,smul_eq_mul,clause_count]
  ring

def file (v : ℕ) := HistoryCNF.serialize (formula v)

theorem raw_sat (v : ℕ) : HistoryCNF.BinarySAT (file v) :=
  (HistoryCNF.serialize_sat_iff _).2 ⟨_,all_false v⟩

theorem raw_length (v : ℕ) : (file v).length≤1+(2*(width v).size+3)*(16*Fintype.card (Edge v)) := by
  simpa only [file,records] using HistoryCNF.serialize_length (formula v)

theorem twice_edges (v : ℕ) : 2*Fintype.card (Edge v)=v*(v-1) := by
  have h := IsingPatchNetwork.cable_count v
  simp only [IsingPatchNetwork.Cable,Fintype.card_prod,Fintype.card_fin,Finset.offDiag_card,
    Finset.card_univ] at h
  change 2*Fintype.card (Increasing v)=v*(v-1)
  rw [Nat.mul_sub,Nat.mul_one]
  omega

end PhysicalPnp.ClauseFrontierOrder.Parity
