import PhysicalPnp.ClauseCoverSearch

/-! A simultaneous pure-literal sweep before bounded branching. Each returned
assignment is checked against the original CNF. The affirmative-negative
rule appears in Davis, Logemann and Loveland, *A machine program for
theorem-proving* (1962), https://doi.org/10.1145/368273.368557. -/
namespace PhysicalPnp.ClausePureRepair

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

def occurs [DecidableEq α] (F : CNF α) (i : α) (b : Bool) : Bool :=
  F.any (fun c => c.contains (i,b))

theorem occurs_iff [DecidableEq α] (F : CNF α) (i : α) (b : Bool) :
    occurs F i b=true ↔ ∃c∈F,(i,b)∈c := by simp [occurs,List.any_eq_true]

/-- Unused variables and variables with both polarities retain their residual assignment. -/
def choose : Bool → Bool → Option Bool
  | true,false => some false
  | false,true => some true
  | _,_ => none

def pin [DecidableEq α] (F : CNF α) (i : α) : Option Bool :=
  choose (occurs F i false) (occurs F i true)

theorem pin_some [DecidableEq α] (F : CNF α) (i : α) (b : Bool) :
    pin F i=some b ↔ occurs F i b=true ∧ occurs F i (!b)=false := by
  cases b <;> cases lo : occurs F i false <;> cases hi : occurs F i true <;> simp [pin,lo,hi,choose]

def discharged (pins : α→Option Bool) (c : CNF.Clause α) : Bool :=
  c.any fun l => pins l.1 == some l.2

theorem discharged_iff (pins : α→Option Bool) (c : CNF.Clause α) :
    discharged pins c=true ↔ ∃ l∈c,pins l.1=some l.2 := by simp [discharged,List.any_eq_true]

def prune (pins : α→Option Bool) (F : CNF α) : CNF α := F.filter (fun c => !discharged pins c)

def table (F : Formula n) : Vector (Option Bool) n := Vector.ofFn (pin F)

theorem table_get (F : Formula n) : (table F).get=pin F := by
  funext i
  simp [table,Vector.get]

def residual (F : Formula n) : Formula n := prune (table F).get F

def fill (pins : α→Option Bool) (x : α→Bool) (i : α) := (pins i).getD (x i)

def restore (p : Vector (Option Bool) n) (v : Vector Bool n) : Vector Bool n :=
  Vector.ofFn (fill p.get v.get)

theorem restore_get (F : Formula n) (v : Vector Bool n) :
    (restore (table F) v).get=fill (pin F) v.get := by
  funext i
  simp [restore,Vector.get,table_get]

private theorem agrees [DecidableEq α] (F : CNF α) (c : CNF.Clause α) (hc : c∈F)
    (l : α×Bool) (hl : l∈c) (b : Bool) (fixed : pin F l.1=some b) : b=l.2 := by
  have ok := ((pin_some F l.1 b).mp fixed).2
  have present := (occurs_iff F l.1 l.2).mpr ⟨c,hc,hl⟩
  rcases l with ⟨i,s⟩
  cases b <;> cases s <;> simp_all

theorem kept_free [DecidableEq α] (F : CNF α) (c : CNF.Clause α) (hc : c∈F)
    (kept : discharged (pin F) c=false) (l : α×Bool) (hl : l∈c) : pin F l.1=none := by
  cases fixed : pin F l.1 with
  | none => rfl
  | some b =>
    obtain rfl := agrees F c hc l hl b fixed
    have eq := (discharged_iff (pin F) c).mpr ⟨l,hl,fixed⟩
    simp [kept] at eq

theorem restored_eval [DecidableEq α] (F : CNF α) (x : α→Bool) :
    F.eval (fill (pin F) x)=true ↔ (prune (pin F) F).eval x=true := by
  have same (c : CNF.Clause α) (hc : c∈F) (keep : discharged (pin F) c=false) :
      c.eval (fill (pin F) x)=true ↔ c.eval x=true := by
    simp only [CNF.Clause.eval,List.any_eq_true]
    exact exists_congr (fun l => and_congr_right (fun mem => by simp [fill,kept_free F c hc keep l mem]))
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨source,keep⟩ := List.mem_filter.mp hc
    have fixed : discharged (pin F) c=false := by simpa using keep
    exact (same c source fixed).mp (List.all_eq_true.mp h c source)
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    cases drop : discharged (pin F) c with
    | false =>
      exact (same c hc drop).mpr (List.all_eq_true.mp h c (List.mem_filter.mpr ⟨hc,by simp [drop]⟩))
    | true =>
      obtain ⟨l,hl,yes⟩ := (discharged_iff _ _).mp drop
      exact List.any_eq_true.mpr ⟨l,hl,by simp [fill,yes]⟩

theorem equivalent (F : Formula n) : (∃x,F.eval x=true) ↔ ∃x,(residual F).eval x=true := by
  rw [residual,table_get]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,List.all_eq_true.mpr (fun c hc => List.all_eq_true.mp h c (List.mem_filter.mp hc).1)⟩
  · rintro ⟨x,h⟩
    exact ⟨fill (pin F) x,(restored_eval F x).mpr h⟩

def run (k : ℕ) (F : Formula n) : Option (Vector Bool n) :=
  let p := table F
  let small := prune p.get F
  ((ClauseCoverSearch.run k small).map (restore p)).filter (fun v => F.eval v.get)

theorem sound (k : ℕ) (F : Formula n) (v : Vector Bool n) (hit : run k F=some v) :
    F.eval v.get=true := (Option.filter_eq_some.mp hit).2

theorem returns (k : ℕ) (F : Formula n) :
    (run k F).isSome=(ClauseCoverSearch.run k (residual F)).isSome := by
  change (((ClauseCoverSearch.run k (residual F)).map _).filter _).isSome=_
  cases step : ClauseCoverSearch.run k (residual F) with
  | none => rfl
  | some v =>
    have ok := ClauseCoverSearch.sound k (residual F) v step
    rw [residual,table_get] at ok
    have valid : F.eval (restore (table F) v).get=true := by
      rw [restore_get]
      exact (restored_eval F v.get).mpr ok
    simp [Option.filter,valid]

theorem on_cover (k : ℕ) (F : Formula n) (names : Finset (Fin n)) (size : names.card≤k)
    (cover : ClauseCoverSearch.Covers names (residual F)) : (run k F).isSome=true ↔ ∃x, F.eval x=true := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v.get,sound k F v hv⟩
  · intro h
    obtain ⟨x,ok⟩ := (equivalent F).mp h
    rw [returns]
    exact ClauseCoverSearch.complete k _ names size cover x ok

end PhysicalPnp.ClausePureRepair
