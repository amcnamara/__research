import PhysicalPnp.ClauseDecisionMassFamily
import PhysicalPnp.ClauseDecisionMassWork

/-! A uniform public elimination step recognizes the guarded benchmark at
arbitrary pivot degree. A checked witness for a retained all-false word
then suffices whenever the two input signs are compatible. -/

namespace PhysicalPnp.ClauseDecisionMass

open Std.Sat
open ClauseSparseEliminate (bins insert strip Move restoreBit)
variable {V : Type*} [DecidableEq V]

/-- Every original mixed-pivot row has its matching public guard, unless
it already contains both pivot signs. -/
def Guarded (u j : V) (F : CNF V) : Prop :=
  ∀ c∈F, ∀b,(u,b)∈c → (u,!b)∉c → (j,b)∈c

theorem guards_in_bins {u j : V} (different : j≠u) (F : CNF V) (allowed : Guarded u j F) :
    (∀c∈(bins u F).positive,(j,true)∈c) ∧ (∀c∈(bins u F).negative,(j,false)∈c) := by
  induction F with
  | nil => simp [bins,ClauseSparseEliminate.empty]
  | cons c cs ih =>
    obtain ⟨pos,neg⟩:=ih (fun d h=>allowed d (by simp [h]))
    have retain (b : Bool) (h : (u,b)∈c) (no : (u,!b)∉c) : (j,b)∈strip u c :=
      List.mem_filter.mpr ⟨allowed c (by simp) b h no,by simpa using different⟩
    change (∀d∈(insert u c (bins u cs)).positive,_) ∧ (∀d∈(insert u c (bins u cs)).negative,_)
    cases hp:c.contains (u,true) <;> cases hn:c.contains (u,false) <;>
      simp only [ClauseSparseEliminate.insert,hp,hn,List.forall_mem_cons] <;> simp at hp hn <;>
      simp_all

theorem guarded_transparent {u j : V} (different : j≠u) (F : CNF V)
    (h : Guarded u j F) : transparent (bins u F)=true := by
  obtain ⟨p,q⟩:=guards_in_bins different F h
  apply (transparent_iff _).mpr
  intro x
  cases hx:x j with
  | false => exact Or.inr (List.all_eq_true.mpr fun c hc=>
      List.any_eq_true.mpr ⟨(j,false),q c hc,by simp [hx]⟩)
  | true => exact Or.inl (List.all_eq_true.mpr fun c hc=>
      List.any_eq_true.mpr ⟨(j,true),p c hc,by simp [hx]⟩)

/-- Try the public pivot, test one residual assignment, and return an
original witness when that test succeeds. -/
def tryZero (F : CNF V) (u : V) : Option (V→Bool) := do
  let m ← erase F u
  if m.residual.eval (fun _=>false) then return restoreBit u m (fun _=>false) else none

theorem tryZero_sound {F : CNF V} {u : V} {x : V→Bool} (h : tryZero F u=some x) :
    F.eval x=true := by
  cases hm:erase F u with
  | none => simp [tryZero,hm] at h
  | some m =>
    cases good:m.residual.eval (fun _=>false) with
    | false => simp [tryZero,hm,good] at h
    | true => simp [tryZero,hm,good] at h;subst x;exact (restore hm _).trans good

namespace Family

open RobustWitness (Formula)

private theorem separate (n : ℕ) : control n≠pivot n := by simp [control,pivot]

private theorem noTail (b s : Bool) (c : CNF.Clause (Fin n)) : (pivot n,s)∉tail b c := by
  rw [tail,List.mem_cons]
  simp [CNF.Clause.relabel,List.mem_map,pivot,control,data,Fin.ext_iff]

theorem guarded (F : Formula n) (tag : Bool) : Guarded (pivot n) (control n) (formula F tag) := by
  intro c hc b hit other
  have bankCase (s : Bool) (inside : c∈bank s F) : (control n,b)∈c := by
    obtain ⟨d,_,rfl⟩:=List.mem_map.mp inside
    rcases List.mem_cons.mp hit with eq|inside
    · have eqs : b=s:=congrArg Prod.snd eq
      subst s
      simp [tail]
    · exact False.elim (noTail s b d inside)
  simp only [formula,List.mem_append] at hc
  rcases hc with ((pin|first)|second)|dir
  · simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at pin
    rcases pin with rfl|rfl <;> simp [separate n,Ne.symm (separate n)] at hit
  · exact bankCase true first
  · exact bankCase false second
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp dir
    cases b <;> simp_all

theorem erases (F : Formula n) (tag : Bool) :
    ∃m,erase (formula F tag) (pivot n)=some m := by
  simp [erase,guarded_transparent (separate n) _ (guarded F tag)]

theorem direct (F : Formula n) (tag : Bool) (x : Fin (n+2)→Bool) :
    (formula F tag).eval x=(tag && !(x (control n)) && (x (pivot n) || F.eval (x∘data))) := by
  have h:=value F tag (x 0) (Fin.tail x 0) (Fin.tail (Fin.tail x))
  have same : setting (x 0) (Fin.tail x 0) (Fin.tail (Fin.tail x))=x := by simp [setting]
  rw [same] at h
  exact h

theorem residual {F : Formula n} {tag : Bool} {m : Move (Fin (n+2))}
    (hit : erase (formula F tag) (pivot n)=some m) (x : Fin (n+2)→Bool) :
    m.residual.eval x=(tag && !(x (control n))) := by
  apply Bool.eq_iff_iff.mpr
  rw [projected hit]
  constructor
  · rintro ⟨b,h⟩
    rw [direct,Function.update_of_ne (separate n),Bool.and_eq_true] at h
    exact h.1
  · intro h
    exact ⟨true,by simp only [direct,Function.update_of_ne (separate n),Function.update_self,
      Bool.true_or,Bool.and_true];exact h⟩

theorem tryZero_verdict (F : Formula n) (tag : Bool) :
    (tryZero (formula F tag) (pivot n)).isSome=tag := by
  obtain ⟨m,h⟩:=erases F tag
  cases tag <;> simp [tryZero,h,residual h]

end Family
end PhysicalPnp.ClauseDecisionMass
