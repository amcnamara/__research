import PhysicalPnp.ClauseSparseEliminateSweep

/-! On a unate formula the actual sparse elimination pass discards precisely
the clauses incident to the visited columns. Both duplicate visits and
unused columns are allowed. An empty row survives every pass. -/
namespace PhysicalPnp.AnchoredWordProjection

open Std.Sat (CNF)
open ClauseSparseEliminate

variable {α : Type*} [DecidableEq α]

def Unate (values : α → Bool) (F : CNF α) : Prop :=
  ∀ c ∈ F, ∀ l ∈ c, l.2=values l.1

def untouched (u : α) (c : CNF.Clause α) := !(c.contains (u,false) || c.contains (u,true))

theorem untouched_iff (u : α) (c : CNF.Clause α) :
    untouched u c=true ↔ ∀ l ∈ c, l.1≠u := by
  rw [untouched,Bool.not_eq_true',Bool.or_eq_false_iff]
  simp only [Bool.eq_false_iff,List.contains_iff_mem]
  constructor
  · rintro ⟨neg,pos⟩ ⟨i,b⟩ mem rfl
    cases b
    · exact neg (List.contains_iff_mem.mpr mem)
    · exact pos (List.contains_iff_mem.mpr mem)
  · intro h; exact ⟨fun m=>h (u,false) (List.contains_iff_mem.mp m) rfl,fun m=>h (u,true) (List.contains_iff_mem.mp m) rfl⟩

private theorem kept (u : α) (F : CNF α) : (bins u F).kept=F.filter (untouched u) := by
  induction F with
  | nil=>rfl
  | cons c cs ih=>
    change (ClauseSparseEliminate.insert u c (bins u cs)).kept=_
    cases neg : c.contains (u,false) <;> cases pos : c.contains (u,true)
    all_goals simp only [ClauseSparseEliminate.insert,neg,pos,List.filter_cons,untouched,ih]; try rfl
    have same : strip u c=c := List.filter_eq_self.mpr fun l hl=>decide_eq_true
      ((untouched_iff u c).mp (by rw [untouched,neg,pos];rfl) l hl)
    rw [same];rfl

private theorem step_of_absent (F : CNF α) (u : α) (b : Bool) (missing : rowCount F u b=0) :
    ∃ m, step F u=some m ∧ m.residual=F.filter (untouched u) := by
  obtain ⟨p,n⟩ := bin_counts F u
  cases b with
  | true =>
    have empty : (bins u F).positive=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (p.trans_eq missing))
    exact ⟨⟨_,[]⟩,by simp [step,empty,resolve],kept u F⟩
  | false =>
    have empty : (bins u F).negative=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (n.trans_eq missing))
    refine ⟨⟨_,(bins u F).positive⟩,?_,kept u F⟩
    cases hx:(bins u F).positive <;> simp [step,empty,hx,resolve]

theorem sweep_filter (values : α → Bool) (us : List α) (F : CNF α) (all : Unate values F) :
    (ClauseSparseEliminate.sweep us F).residual = F.filter (fun c=>us.all (untouched · c)) := by
  induction us generalizing F with
  | nil=>simp [ClauseSparseEliminate.sweep]
  | cons u us ih=>
    have missing : rowCount F u (!values u)=0 := by
      apply List.countP_eq_zero.mpr
      intro c hc; simp only [List.contains_iff_mem]
      intro member; have bad:=all c hc (u,!values u) member; simp at bad
    obtain ⟨m,got,res⟩:=step_of_absent F u (!values u) missing
    have sub : Unate values (F.filter (untouched u)) := fun c hc=>all c (List.mem_filter.mp hc).1
    simp only [ClauseSparseEliminate.sweep,got,res,ih _ sub,List.filter_filter,List.all_cons]
    congr 1; funext c; exact Bool.and_comm ..

theorem full_sweep (values : α → Bool) (us : List α) (cover : ∀ i, i ∈ us)
    (F : CNF α) (all : Unate values F) : (ClauseSparseEliminate.sweep us F).residual = F.filter List.isEmpty := by
  rw [sweep_filter values us F all]
  apply List.filter_congr
  intro c _
  cases c with
  | nil=>simp [untouched]
  | cons l ls=>
    simp only [List.isEmpty_cons,List.all_eq_false]
    exact ⟨l.1,cover l.1,fun h=>(untouched_iff l.1 (l::ls)).mp h l (by simp) rfl⟩

end PhysicalPnp.AnchoredWordProjection
