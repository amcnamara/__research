import PhysicalPnp.ClauseSparseEliminateWork

/-! A mixed Davis–Putnam pivot can disappear with no new rows when every
opposite-polarity resolvent is a tautology. The test here checks literal
lists, allows repeated occurrences, and does not bound either polarity's
degree. The two branch indicators also record the precise multiplicity
discarded by taking their Boolean disjunction.

Variable elimination with tautological resolvents discarded is classical.
See Eén and Biere, *Effective Preprocessing in SAT through Variable and
Clause Elimination* (2005), https://research.chalmers.se/en/publication/115015. -/

namespace PhysicalPnp.ClauseDecisionMass

open Std.Sat
open ClauseSparseEliminate (Bins bins Move)
variable {V : Type*} [DecidableEq V]

def opposite (l : V×Bool) : V×Bool := (l.1,!l.2)

def taut (c : CNF.Clause V) : Bool := c.any (fun l=>c.contains (opposite l))

/-- List syntax exactly characterizes a universally true clause. -/
theorem taut_iff (c : CNF.Clause V) : taut c=true ↔ ∀x : V→Bool,c.eval x=true := by
  constructor
  · intro h x
    obtain ⟨⟨i,b⟩,mem,other⟩:=List.any_eq_true.mp h
    have opp : (i,!b)∈c:=List.contains_iff_mem.mp other
    apply List.any_eq_true.mpr
    by_cases same:x i=b
    · exact ⟨(i,b),mem,by simp [same]⟩
    · have eq : x i = !b := by cases hv:x i <;> cases b <;> simp_all
      exact ⟨(i,!b),opp,by simp [eq]⟩
  · intro all
    let x : V→Bool:=fun i=>c.contains (i,false)
    obtain ⟨⟨i,b⟩,mem,hit⟩:=List.any_eq_true.mp (all x)
    cases b with
    | false =>
      have inside : x i=true := List.contains_iff_mem.mpr mem
      simp [inside] at hit
    | true =>
      have inside : (i,false)∈c := List.contains_iff_mem.mp (by simpa using hit : x i=true)
      exact List.any_eq_true.mpr ⟨(i,true),mem,List.contains_iff_mem.mpr inside⟩

def transparent (s : Bins V) : Bool :=
  s.positive.all (fun c=>s.negative.all (fun d=>taut (c++d)))

theorem transparent_iff (s : Bins V) : transparent s=true ↔
    ∀ x : V→Bool,s.positive.eval x=true ∨ s.negative.eval x=true := by
  constructor
  · intro ok x
    by_cases hp : s.positive.eval x=true
    · exact Or.inl hp
    right
    obtain ⟨c,hc,miss⟩ : ∃ c∈s.positive,c.eval x=false := by
      simpa only [CNF.eval,Bool.not_eq_true,List.all_eq_false] using hp
    apply List.all_eq_true.mpr
    intro d hd
    have both:=(taut_iff _).mp (List.all_eq_true.mp (List.all_eq_true.mp ok c hc) d hd) x
    change (c++d).any _=true at both
    rw [List.any_append] at both
    change c.any _=false at miss
    rwa [miss,Bool.false_or] at both
  · intro cover
    apply List.all_eq_true.mpr
    intro c hc
    apply List.all_eq_true.mpr
    intro d hd
    apply (taut_iff _).mpr
    intro x
    change (c++d).any _=true
    rw [List.any_append,Bool.or_eq_true]
    rcases cover x with pos|neg
    · exact Or.inl (List.all_eq_true.mp pos c hc)
    · exact Or.inr (List.all_eq_true.mp neg d hd)

def erase (F : CNF V) (u : V) : Option (Move V) :=
  let s:=bins u F
  if transparent s then some ⟨s.kept,s.positive⟩ else none

private theorem fields {F : CNF V} {u : V} {m : Move V} (ok : erase F u=some m) :
    transparent (bins u F)=true ∧ m.residual=(bins u F).kept ∧ m.positive=(bins u F).positive := by
  unfold erase at ok
  dsimp only at ok
  split at ok
  · cases ok; exact ⟨by assumption,rfl,rfl⟩
  · contradiction

theorem restore {F : CNF V} {u : V} {m : Move V} (ok : erase F u=some m) (x : V→Bool) :
    F.eval (ClauseSparseEliminate.restoreBit u m x)=m.residual.eval x := by
  obtain ⟨t,kept,pos⟩:=fields ok
  rcases (transparent_iff _).mp t x with hp|hn
  · simp [ClauseSparseEliminate.restoreBit,ClauseSparseEliminate.bins_eval,kept,pos,hp]
  · rw [ClauseSparseEliminate.restoreBit,ClauseSparseEliminate.bins_eval,kept,pos,hn]
    cases (bins u F).positive.eval x <;> simp

/-- Exact existential projection for each individual setting of the
remaining sites. The same repair can be used for all residual models. -/
theorem projected {F : CNF V} {u : V} {m : Move V} (ok : erase F u=some m) (x : V→Bool) :
    m.residual.eval x=true ↔ ∃b,F.eval (Function.update x u b)=true := by
  constructor
  · exact fun h=>⟨_,(restore ok x).trans h⟩
  · rintro ⟨b,h⟩
    rw [ClauseSparseEliminate.bins_eval,Bool.and_eq_true] at h
    rw [(fields ok).2.1]
    exact h.1

theorem equisat {F : CNF V} {u : V} {m : Move V} (ok : erase F u=some m) :
    (∃x,F.eval x=true) ↔ ∃x,m.residual.eval x=true := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,(projected ok x).mpr ⟨x u,by simpa using h⟩⟩
  · rintro ⟨x,h⟩
    exact ⟨_,(restore ok x).trans h⟩

theorem multiplicity {F : CNF V} {u : V} {m : Move V} (ok : erase F u=some m) (x : V→Bool) :
    (F.eval (Function.update x u false)).toNat + (F.eval (Function.update x u true)).toNat =
      if m.residual.eval x then
        (if (bins u F).positive.eval x && (bins u F).negative.eval x then 2 else 1)
      else 0 := by
  obtain ⟨t,kept,_⟩:=fields ok
  have atLeastOne:=(transparent_iff _).mp t x
  rw [ClauseSparseEliminate.bins_eval,ClauseSparseEliminate.bins_eval,kept]
  cases hp:(bins u F).positive.eval x <;> cases hn:(bins u F).negative.eval x <;>
    cases (bins u F).kept.eval x <;> simp_all

end PhysicalPnp.ClauseDecisionMass
