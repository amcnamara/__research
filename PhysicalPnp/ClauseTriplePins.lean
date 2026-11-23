import PhysicalPnp.LocalReferenceSpin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort

/-! A program installs any subset of the positive clauses on unordered
k-subsets. Pinning sites false has an explicit best completion, since every
literal is positive. Queries of size k read one independent program bit. -/
namespace PhysicalPnp.ClauseTriplePins

open LocalReferenceSpin (Formula)
open Std.Sat (CNF)

abbrev Position (n k : ℕ) := {s : Finset (Fin n) // s.card=k}
abbrev Program (n k : ℕ) := Position n k→Bool

theorem position_count (n k : ℕ) : Fintype.card (Position n k)=n.choose k := by
  simp [Position]

theorem program_count (n k : ℕ) : Fintype.card (Program n k)=2^(n.choose k) := by
  simp [Program,Fintype.card_fun,position_count]

/-- Directly enumerate fixed-length combinations from the ordered site list. -/
def positions (n k : ℕ) : List (Position n k) :=
  ((List.finRange n).sublistsLen k).attach.map (fun p=>⟨p.1.toFinset,by
    obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp p.2
    exact (List.toFinset_card_of_nodup (sub.nodup (List.nodup_finRange n))).trans len⟩)

@[simp] theorem positions_length (n k : ℕ) : (positions n k).length=n.choose k := by
  simp [positions,List.length_sublistsLen]

@[simp] theorem mem_positions (s : Position n k) : s∈positions n k := by
  let xs := (List.finRange n).filter (fun i=>decide (i∈s.val))
  have keys : xs.toFinset=s.val := by ext i; simp [xs]
  have len : xs.length=k := by
    rw [←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),keys,s.property]
  have mem : xs∈(List.finRange n).sublistsLen k := List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩
  exact List.mem_map.mpr ⟨⟨xs,mem⟩,List.mem_attach ..,Subtype.ext keys⟩

theorem positions_nodup (n k : ℕ) : (positions n k).Nodup := by
  have allKeys : (positions n k).toFinset=Finset.univ := by ext s; simp
  have size : (positions n k).toFinset.card=(positions n k).length := by simp [allKeys,position_count]
  have ms : (↑(positions n k) : Multiset (Position n k)).Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m:=(↑(positions n k) : Multiset (Position n k)))).mp size
  exact Multiset.coe_nodup.mp ms

def clause (s : Position n k) : CNF.Clause (Fin n) := (s.val.sort (·≤·)).map (fun i=>(i,true))
def formula (P : Program n k) : Formula n := ((positions n k).filter P).map clause

theorem records (P : Program n k) :
    (formula P).length=(Finset.univ.filter (fun s=>P s)).card := by
  let selected := (positions n k).filter P
  have eq : selected.toFinset=Finset.univ.filter (fun s=>P s) := by ext s; simp [selected]
  rw [←eq,List.toFinset_card_of_nodup ((positions_nodup n k).filter P)]
  exact List.length_map ..

theorem width (P : Program n k) (c) (mem : c∈formula P) : c.length=k := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  simp [clause,s.property]

theorem positive (P : Program n k) (c) (mem : c∈formula P) (lit) (occurs : lit∈c) : lit.2=true := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp occurs
  rfl

theorem clause_iff (s : Position n k) (x : Fin n→Bool) : (clause s).eval x=true ↔ ∃i∈s.val,x i=true := by
  simp [clause,CNF.Clause.eval,List.any_eq_true]

theorem eval_iff (P : Program n k) (x : Fin n→Bool) :
    (formula P).eval x=true ↔ ∀s,P s=true → ∃i∈s.val,x i=true := by
  rw [formula,CNF.eval,List.all_eq_true]
  constructor
  · intro all s on
    exact (clause_iff s x).mp (all _ (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨mem_positions s,on⟩,rfl⟩))
  · intro all c mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact (clause_iff s x).mpr (all s (List.mem_filter.mp hs).2)

def Feasible (F : Formula n) (S : Finset (Fin n)) := ∃x,F.eval x=true ∧ ∀i∈S,x i=false

def completion (S : Finset (Fin n)) (i : Fin n) := decide (i∉S)

theorem completion_iff (P : Program n k) (S : Finset (Fin n)) :
    (formula P).eval (completion S)=true ↔ ∀s,P s=true → ¬s.val⊆S := by
  rw [eval_iff]
  simp only [completion,decide_eq_true_eq,Finset.not_subset]

theorem feasible_iff (P : Program n k) (S : Finset (Fin n)) :
    Feasible (formula P) S ↔ ∀s,P s=true → ¬s.val⊆S := by
  constructor
  · rintro ⟨x,sat,pinned⟩ s selected sub
    obtain ⟨i,mem,on⟩ := (eval_iff P x).mp sat s selected
    exact Bool.noConfusion (on.symm.trans (pinned i (sub mem)))
  · intro ok
    exact ⟨completion S,(completion_iff ..).mpr ok,fun i hi=>by simp [completion,hi]⟩

theorem query_iff (P : Program n k) (s : Position n k) : Feasible (formula P) s.val ↔ P s=false := by
  rw [feasible_iff]
  constructor
  · intro h; exact Bool.eq_false_iff.mpr (fun on=>h s on (Finset.Subset.refl _))
  · intro no t yes sub
    have eq : t=s := Subtype.ext (Finset.eq_of_subset_of_card_le sub (s.property.trans t.property.symm).le)
    exact Bool.noConfusion (yes.symm.trans (eq ▸ no))

def reply (P : Program n k) (s : Position n k) := (formula P).eval (completion s.val)

theorem reply_eq (P : Program n k) (s : Position n k) : reply P s= !(P s) := by
  have h := ((completion_iff P s.val).trans (feasible_iff P s.val).symm).trans (query_iff P s)
  cases r : reply P s <;> cases p : P s <;> simp_all [reply]

theorem smaller (P : Program n k) (S : Finset (Fin n)) (small : S.card<k) : Feasible (formula P) S := by
  apply (feasible_iff ..).mpr
  intro s _ sub
  have le := Finset.card_le_card sub
  rw [s.property] at le
  omega

theorem unpinned (P : Program n k) (hk : 0<k) : (formula P).eval (fun _=>true)=true := by
  have h := (completion_iff P ∅).mpr ((feasible_iff P ∅).mp (smaller P ∅ (by simpa using hk)))
  simpa [completion] using h

/-- Arbitrarily many consistent positive pins may accompany fewer than k
negative pins. The same explicit completion realizes them all. -/
theorem mixed (P : Program n k) (no yes : Finset (Fin n)) (small : no.card<k) (sep : Disjoint no yes) :
    (formula P).eval (completion no)=true ∧ (∀i∈no,completion no i=false) ∧ (∀i∈yes,completion no i=true) := by
  refine ⟨(completion_iff ..).mpr ((feasible_iff ..).mp (smaller P no small)),
    fun i hi=>by simp [completion,hi],?_⟩
  intro i hi
  exact decide_eq_true (fun hn=>Finset.disjoint_left.mp sep hn hi)

theorem clause_budget (P : Program n k) : (formula P).length≤n.choose k := by
  rw [formula,List.length_map,←positions_length]
  exact List.length_filter_le ..

theorem out_of_range (P : Program n k) (small : n<k) : formula P=[] := by
  have h := clause_budget P
  rw [Nat.choose_eq_zero_of_lt small] at h
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)

theorem independent (answers : Position n k→Bool) :
    ∃P : Program n k,(∀s,reply P s=answers s) ∧ ∀S : Finset (Fin n),S.card<k → Feasible (formula P) S :=
  ⟨fun s=> !(answers s),fun s=>by simp [reply_eq],smaller _⟩

end PhysicalPnp.ClauseTriplePins
