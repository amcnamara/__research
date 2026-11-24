import PhysicalPnp.HistoryCNF
import Mathlib.Data.Fintype.Order

/-! A state records exactly which *indexed clauses* already have a true
literal in the inspected variables. Its semantic counterpart records all
suffix assignments that would complete the current prefix to a model. -/
namespace PhysicalPnp.ClauseFrontierOrder
open Std.Sat

variable {V X Y T A : Type} [DecidableEq V]

def mix (U : Finset V) (x y : V→Bool) : V→Bool := fun i=>if i∈U then x i else y i

@[simp] theorem mix_same (U : Finset V) (x : V→Bool) : mix U x x=x := by
  funext i; simp [mix]

def hit (U : Finset V) (x : V→Bool) (c : CNF.Clause V) : Bool :=
  c.any fun l=>decide (l.1∈U) && (x l.1 == l.2)

theorem hit_iff (U : Finset V) (x : V→Bool) (c : CNF.Clause V) :
    hit U x c=true ↔ ∃ l∈c,l.1∈U ∧ x l.1=l.2 := by simp [hit]

def rows (F : CNF V) (U : Finset V) (x : V→Bool) : Finset (Fin F.length) :=
  Finset.univ.filter fun i => hit U x (F.get i)

theorem rows_le (F : CNF V) (U : Finset V) (x y : V→Bool) :
    rows F U x⊆rows F U y ↔ ∀c∈F,hit U x c=true → hit U y c=true := by
  constructor
  · intro sub c hc seen
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    simpa only [rows,Finset.mem_filter,Finset.mem_univ,true_and] using
      sub (show i∈rows F U x by simpa [rows] using seen)
  · intro sub i hi
    simpa only [rows,Finset.mem_filter,Finset.mem_univ,true_and] using
      sub (F.get i) (List.get_mem ..) (by simpa [rows] using hi)

def decision (F : CNF V) (U : Finset V) (x y : V→Bool) : Bool := F.eval (mix U x y)

theorem rows_mono (F : CNF V) (U : Finset V) (x y z : V→Bool)
    (sub : rows F U x⊆rows F U y) (yes : decision F U x z=true) : decision F U y z=true := by
  have all_ := List.all_eq_true.mp (show F.all (fun c=>c.eval (mix U x z))=true from yes)
  apply List.all_eq_true.mpr
  intro c mem
  obtain ⟨l,lc,good⟩ := List.any_eq_true.mp (all_ c mem)
  change (mix U x z l.1 == l.2)=true at good
  by_cases inside : l.1∈U
  · have h := (rows_le F U x y).mp sub c mem ((hit_iff ..).mpr ⟨l,lc,inside,by simpa [mix,inside] using good⟩)
    obtain ⟨a,ac,au,ok⟩ := (hit_iff ..).mp h
    exact List.any_eq_true.mpr ⟨a,ac,by change (mix U y z a.1 == a.2)=true; simp [mix,au,ok]⟩
  · exact List.any_eq_true.mpr ⟨l,lc,by change (mix U y z l.1 == l.2)=true; simpa [mix,inside] using good⟩

variable [Fintype V]

def residual (F : CNF V) (U : Finset V) (x : V→Bool) : Finset (V→Bool) :=
  Finset.univ.filter fun y=>decision F U x y

theorem residual_mono (F : CNF V) (U : Finset V) (x y z : V→Bool)
    (sub : residual F U x⊆residual F U y) (yes : decision F U x z=true) : decision F U y z=true := by
  simpa [residual] using sub (show z∈residual F U x by simpa [residual] using yes)

/-- Count attainable inclusion-maximal states which admit at least one
accepting suffix. Dominance is tested against every prefix, even a dead one. -/
def maxLive [Fintype X] [Fintype Y] [DecidableEq A] (score : X→Finset A) (run : X→Y→Bool) :
    Finset (Finset A) :=
  (Finset.univ.image score).filter fun t=>
    (∃ x y,score x=t ∧ run x y=true) ∧ ∀ x,t⊆score x → score x⊆t

theorem certified_count [Fintype X] [Fintype Y] [Fintype T] [DecidableEq A]
    (score : X→Finset A) (run : X→Y→Bool)
    (mono : ∀x z y,score x⊆score z → run x y=true → run z y=true)
    (seed : T→X) (suffix : T→Y) (accept : ∀u,run (seed u) (suffix u)=true)
    (exclusive : ∀x u v,run x (suffix u)=true → run x (suffix v)=true → u=v) :
    Fintype.card T≤(maxLive score run).card := by
  classical
  let all_ := Finset.univ.image score
  have above (u : T) : ∃ x, score (seed u)⊆score x ∧ Maximal (·∈all_) (score x) := by
    obtain ⟨t,sub,m⟩ := all_.exists_le_maximal (Finset.mem_image_of_mem score (Finset.mem_univ (seed u)))
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp m.1
    exact ⟨x,sub,m⟩
  choose x sub max_ using above
  have yes (u) := mono _ _ _ (sub u) (accept u)
  have mem (u) : score (x u)∈maxLive score run := by
    apply Finset.mem_filter.mpr
    exact ⟨(max_ u).1,⟨x u,suffix u,rfl,yes u⟩,
      fun z h=>(max_ u).2 (Finset.mem_image_of_mem score (Finset.mem_univ z)) h⟩
  let f (u : T) : ↥(maxLive score run) := ⟨score (x u),mem u⟩
  have inject : Function.Injective f := by
    intro u v same
    have eq : score (x u)=score (x v) := congrArg Subtype.val same
    exact exclusive (x v) u v (mono _ _ _ eq.le (yes u)) (yes v)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inject

abbrev rowFrontier (F : CNF V) (U : Finset V) := maxLive (rows F U) (decision F U)
abbrev residualFrontier (F : CNF V) (U : Finset V) := maxLive (residual F U) (decision F U)

end PhysicalPnp.ClauseFrontierOrder
