import PhysicalPnp.ClauseLocalAffineLinear
import PhysicalPnp.LocalReferenceSpin

/-! A clause with one negative and one positive literal records a directed
implication. Any recorded edge having a two-edge return path equates its
endpoints in every model. Emit one parity equation per such edge, including
a tautological equation when the endpoints coincide. -/
namespace PhysicalPnp.ClauseImplicationTriangles

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Bits Equation holds Satisfies)
open scoped symmDiff

abbrev Edge (n : ℕ) := Fin n × Fin n

def arc : CNF.Clause (Fin n) → Option (Edge n)
  | [(i,false),(j,true)] => some (i,j)
  | [(j,true),(i,false)] => some (i,j)
  | _ => none

theorem arc_iff (c : CNF.Clause (Fin n)) (i j : Fin n) :
    arc c=some (i,j) ↔ c=[(i,false),(j,true)] ∨ c=[(j,true),(i,false)] := by
  cases c with
  | nil => simp [arc]
  | cons u rest =>
    obtain ⟨k,a⟩ := u
    cases rest with
    | nil => cases a <;> simp [arc]
    | cons v rest =>
      obtain ⟨l,b⟩ := v
      cases rest with
      | nil =>
        cases a <;> cases b <;> simp [arc]
        tauto
      | cons w rest => cases a <;> cases b <;> simp [arc]

def arcs (F : Formula n) := F.filterMap arc

theorem mem_arcs (F : Formula n) (i j : Fin n) :
    (i,j)∈arcs F ↔ [(i,false),(j,true)]∈F ∨ [(j,true),(i,false)]∈F := by
  constructor
  · intro h
    obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp h
    rcases (arc_iff c i j).mp eq with rfl|rfl
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro (mem|mem) <;> exact List.mem_filterMap.mpr ⟨_,mem,rfl⟩

def returns (es : List (Edge n)) (i j : Fin n) :=
  es.any fun e=>e.1==j && es.contains (e.2,i)

theorem returns_iff (es : List (Edge n)) (i j : Fin n) :
    returns es i j=true ↔ ∃k,(j,k)∈es ∧ (k,i)∈es := by
  simp only [returns,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨u,k⟩,mem,equal,next⟩
    exact ⟨k,equal ▸ mem,next⟩
  · rintro ⟨k,mem,next⟩
    exact ⟨(j,k),mem,rfl,next⟩

def linked (F : Formula n) : List (Edge n) :=
  let es := arcs F
  es.filter fun e=>returns es e.1 e.2

theorem linked_iff (F : Formula n) (i j : Fin n) :
    (i,j)∈linked F ↔ (i,j)∈arcs F ∧ ∃k,(j,k)∈arcs F ∧ (k,i)∈arcs F := by
  simp only [linked,List.mem_filter,returns_iff]

/-- Symmetric difference makes the repeated endpoint cancel. -/
def tie (i j : Fin n) : Equation n := ({i} ∆ {j},false)

@[simp] theorem tie_iff (i j : Fin n) (x : Bits n) : holds (tie i j) x ↔ x i=x j := by
  simp only [holds,tie,ClauseWalsh.parity_symmDiff,ClauseWalsh.parity_singleton]
  cases x i <;> cases x j <;> decide

def equations (F : Formula n) := (linked F).map fun e=>tie e.1 e.2

theorem agrees_iff (F : Formula n) (x : Bits n) :
    Satisfies (equations F) x ↔ ∀i j,(i,j)∈linked F → x i=x j := by
  constructor
  · intro h i j mem
    exact (tie_iff i j x).mp (h _ (List.mem_map.mpr ⟨(i,j),mem,rfl⟩))
  · intro h e mem
    obtain ⟨⟨i,j⟩,member,rfl⟩ := List.mem_map.mp mem
    exact (tie_iff i j x).mpr (h i j member)

private theorem forces (F : Formula n) (x : Bits n) (sat : F.eval x=true) (i j : Fin n)
    (edge : (i,j)∈arcs F) : x i=true → x j=true := by
  intro hi
  have all := List.all_eq_true.mp sat
  rcases (mem_arcs F i j).mp edge with h|h <;>
    simpa [CNF.Clause.eval,hi] using all _ h

theorem sound (F : Formula n) (x : Bits n) (sat : F.eval x=true) : Satisfies (equations F) x := by
  apply (agrees_iff F x).mpr
  intro i j mem
  obtain ⟨a,k,b,c⟩ := (linked_iff F i j).mp mem
  exact Bool.eq_iff_iff.mpr ⟨forces F x sat _ _ a,(forces F x sat _ _ c).comp (forces F x sat _ _ b)⟩

theorem linked_agrees (F : Formula n) (x : Bits n) (sat : F.eval x=true) :
    ∀e∈linked F,x e.1=x e.2 := fun ⟨i,j⟩ mem=>(agrees_iff F x).mp (sound F x sat) i j mem

theorem emitted (F : Formula n) : (equations F).length≤(arcs F).length ∧ (arcs F).length≤F.length :=
  ⟨(List.length_map ..).le.trans (List.length_filter_le ..),List.length_filterMap_le ..⟩

end PhysicalPnp.ClauseImplicationTriangles
