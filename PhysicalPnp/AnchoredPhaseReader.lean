import PhysicalPnp.ClausePairBlindRestriction
import PhysicalPnp.SpectralRawFormula

/-! A one-variable split followed by simultaneous unit substitution and a
unate completion. The returned positive certificate lists actual names
assigned true. A refutation requires both values of the split to fail. -/
namespace PhysicalPnp.AnchoredPhaseReader

open Std.Sat (CNF)
open ClausePairBlindRestriction (restrict)

abbrev Lit (α : Type*) := α × Bool

def opposite (l : Lit α) : Lit α := (l.1,!l.2)

def singles (F : CNF α) : List (Lit α) := F.filterMap (fun c => match c with | [l] => some l | _ => none)

theorem mem_singles (F : CNF α) (l : Lit α) : l∈singles F ↔ [l]∈F := by
  constructor
  · intro h
    obtain ⟨c,mem,hit⟩ := List.mem_filterMap.mp h
    rcases c with _ | ⟨j,t⟩ <;> try contradiction
    rcases t with _ | ⟨_,_⟩ <;> try contradiction
    obtain rfl := Option.some.inj hit
    exact mem
  · intro mem
    exact List.mem_filterMap.mpr ⟨[l],mem,rfl⟩

def Models (F : CNF α) := ∃x,F.eval x=true

theorem eval_iff (F : CNF α) (x : α→Bool) : F.eval x=true ↔ ∀c∈F,∃l∈c,x l.1=l.2 := by
  simp [CNF.eval,CNF.Clause.eval,List.all_eq_true,List.any_eq_true]

theorem fixed {F : CNF α} {x : α→Bool} (yes : F.eval x=true) {l : Lit α} (pin : l∈singles F) : x l.1=l.2 := by
  obtain ⟨k,hk,ok⟩ := (eval_iff ..).mp yes [l] ((mem_singles ..).mp pin)
  simpa using (List.mem_singleton.mp hk) ▸ ok

section
variable [DecidableEq α]

def reduceRow (ps : List (Lit α)) (c : CNF.Clause α) : Option (CNF.Clause α) :=
  if c.any ps.contains then none else some (c.filter (fun l => !(ps.contains (opposite l))))

def reduce (F : CNF α) : CNF α := F.filterMap (reduceRow (singles F))

def Clash (ps : List (Lit α)) : Bool := ps.any fun l => ps.contains (opposite l)

theorem clash_iff (ps : List (Lit α)) : Clash ps=true ↔ ∃l∈ps,opposite l∈ps := by simp [Clash,List.any_eq_true]

theorem clash_no (F : CNF α) (hit : Clash (singles F)=true) : ¬ Models F := by
  rintro ⟨x,yes⟩
  obtain ⟨l,a,b⟩ := (clash_iff _).mp hit
  have l1 := fixed yes a
  have l2 := fixed yes b
  change x l.1= !l.2 at l2
  simp_all

theorem kept (F : CNF α) (c : CNF.Clause α) : c∈reduce F ↔
    ∃d∈F,(∀l∈d,l∉singles F) ∧ c=d.filter (fun l => !((singles F).contains (opposite l))) := by
  constructor
  · intro h
    obtain ⟨d,orig,rest⟩ := List.mem_filterMap.mp h
    unfold reduceRow at rest
    split at rest
    · contradiction
    next miss => exact ⟨d,orig,by simpa [List.any_eq_true] using miss,(Option.some.inj rest).symm⟩
  · rintro ⟨d,orig,miss,rfl⟩
    have off : ¬d.any (singles F).contains=true := by simpa [List.any_eq_true] using miss
    exact List.mem_filterMap.mpr ⟨d,orig,by simp [reduceRow,off]⟩

theorem free_literal (F : CNF α) {c : CNF.Clause α} (hc : c∈reduce F) {l : Lit α} (mem : l∈c) :
    l∉singles F ∧ opposite l∉singles F := by
  obtain ⟨d,_,miss,rfl⟩ := (kept F c).mp hc
  have h := List.mem_filter.mp mem
  exact ⟨miss l h.1,by simpa using h.2⟩

theorem preserves (F : CNF α) (x : α→Bool) (yes : F.eval x=true) : (reduce F).eval x=true := by
  apply (eval_iff ..).mpr
  intro c hc
  obtain ⟨d,old,_,rfl⟩ := (kept F c).mp hc
  obtain ⟨l,mem,on⟩ := (eval_iff ..).mp yes d old
  refine ⟨l,List.mem_filter.mpr ⟨mem,?_⟩,on⟩
  have nope : opposite l∉singles F := by
    intro pin
    have neg := fixed yes pin
    change x l.1 = !l.2 at neg
    simp_all
  simpa using nope

def Unate (F : CNF α) : Prop := ∀c∈F,∀l∈c,∀d∈F,opposite l∉d

def trueNames (ls : List (Lit α)) : List α := ls.filterMap (fun l => if l.2 then some l.1 else none)

omit [DecidableEq α] in
theorem mem_trueNames (ls : List (Lit α)) (i : α) : i∈trueNames ls ↔ (i,true)∈ls := by
  induction ls with
  | nil => simp [trueNames]
  | cons l ls ih => rcases l with ⟨j,b⟩; cases b <;> simp [trueNames] at ih ⊢

def candidate (F : CNF α) := trueNames (singles F) ++ trueNames (reduce F).flatten

def assignment (xs : List α) (i : α) := xs.contains i

private theorem candidate_true (F : CNF α) (i : α) : assignment (candidate F) i=true ↔
    (i,true)∈singles F ∨ ∃c∈reduce F,(i,true)∈c := by
  simp [assignment,candidate,mem_trueNames,List.mem_flatten]

theorem candidate_pin (F : CNF α) (ok : Clash (singles F)=false) {l : Lit α} (pin : l∈singles F) :
    assignment (candidate F) l.1=l.2 := by
  obtain ⟨i,b⟩ := l
  cases b with
  | true => exact (candidate_true ..).mpr (.inl pin)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases (candidate_true ..).mp yes with plus | ⟨c,hc,plus⟩
    · have bad := (clash_iff _).mpr ⟨(i,true),plus,pin⟩
      simp_all
    · exact (free_literal F hc plus).2 pin

theorem candidate_free (F : CNF α) (u : Unate (reduce F)) {c : CNF.Clause α} (hc : c∈reduce F)
    {l : Lit α} (hl : l∈c) : assignment (candidate F) l.1=l.2 := by
  obtain ⟨i,b⟩ := l
  cases b with
  | true => exact (candidate_true ..).mpr (.inr ⟨c,hc,hl⟩)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases (candidate_true ..).mp yes with pin | ⟨d,hd,other⟩
    · exact (free_literal F hc hl).2 pin
    · exact u c hc _ hl d hd other

theorem fill_unate (F : CNF α) (ok : Clash (singles F)=false) (u : Unate (reduce F))
    (nonempty : []∉reduce F) : F.eval (assignment (candidate F))=true := by
  apply (eval_iff ..).mpr
  intro c hc
  by_cases sat : ∃l∈c,l∈singles F
  · obtain ⟨l,hl,hit⟩ := sat; exact ⟨l,hl,candidate_pin F ok hit⟩
  · let d := c.filter (fun l=>!((singles F).contains (opposite l)))
    have hd : d∈reduce F := (kept ..).mpr ⟨c,hc,by simpa using sat,rfl⟩
    have nz : d≠[] := fun eq => nonempty (eq ▸ hd)
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil d nz
    exact ⟨l,(List.mem_filter.mp hl).1,candidate_free F u hd hl⟩

def Monochrome (F : CNF α) (b : Bool) : Prop := ∀c∈F,c.length≠1 → ∀l∈c,l.2=b

theorem mono_unate (F : CNF α) (b : Bool) (mono : Monochrome F b) : Unate (reduce F) := by
  have common (d : CNF.Clause α) (hd : d∈reduce F) (l : Lit α) (hl : l∈d) : l.2=b := by
    obtain ⟨c,hc,miss,rfl⟩ := (kept F d).mp hd
    apply mono c hc _ l (List.mem_filter.mp hl).1
    intro one
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp one
    exact miss p (by simp) ((mem_singles ..).mpr hc)
  intro c hc l hl d hd hit
  have a := common c hc l hl
  have z := common d hd _ hit
  change (!l.2)=b at z
  simp_all

end
end PhysicalPnp.AnchoredPhaseReader
