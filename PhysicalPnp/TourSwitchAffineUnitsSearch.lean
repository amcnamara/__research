import PhysicalPnp.TourSwitchAffineUnits
import PhysicalPnp.TourSwitchTranslationExceptionalWork

/-! Compile modular multipliers into the supplied first permutation tables,
then use the checked exceptional-first search. Both returned choices and the
affine suffix history remain in their original order. -/
namespace PhysicalPnp.TourSwitchAffineUnits

open TourSwitchTranslation (Lane)
open TourSwitchMerge (Table Stores)
open TourSwitchTranslationExceptional (Witness Result)

def scaleTable (a : Lane s) (v : Table (s+1)) : Table (s+1) := v.map (a*·)

theorem scaleTable_stores (a : Lane s) (unit : IsUnit a) (v : Table (s+1))
    (p : Equiv.Perm (Lane s)) (stored : Stores v p) :
    Stores (scaleTable a v) (dilation a unit*p) := by
  intro i
  calc (scaleTable a v).get i = a * v.get i := by simp [scaleTable,Vector.get]
       _ = _ := congrArg (a*·) (stored i)

theorem lap_eq (a r : Lane s) (unit : IsUnit a) (p : Equiv.Perm (Lane s)) :
    (TourSwitchTranslation.Motion.mk false r).perm * (dilation a unit*p) =
      (Motion.mk a r).perm unit * p := by ext; rfl

/-- Charge the suffix pass, its length traversal, and materialization of
both scaled successor arrays. The supplied dense tables are acquired once. -/
def report (ts : Bool→Table (s+1)) (cs : List (Layer s)) : Result :=
  let n := compile cs
  let job := TourSwitchTranslationExceptional.report (fun f=>scaleTable n.scale (ts f)) n.rows
  ⟨job.value,job.tests,job.work+24*(cs.length+1)+20*(s+1)+8⟩

def solve (ts : Bool→Table (s+1)) (cs : List (Layer s)) := (report ts cs).value

def Valid (p : Bool→Equiv.Perm (Lane s)) (cs : List (Layer s)) (w : Witness) : Prop :=
  ∃t : Motion s, ∃unit : IsUnit t.scale, Chosen cs w.2 t ∧ (t.perm unit *p w.1).IsCycleOn Set.univ

theorem sound (ts : Bool→Table (s+1)) (p : Bool→Equiv.Perm (Lane s)) (hp : ∀f,Stores (ts f) (p f))
    (cs : List (Layer s)) (units : ∀c∈cs,IsUnit c.scale) (w : Witness) (hit : solve ts cs=some w) :
    Valid p cs w := by
  let n:=compile cs
  have ua := scale_unit cs units
  let after := fun f=> dilation n.scale ua*p f
  have hp' (f : Bool) := scaleTable_stores n.scale ua (ts f) (p f) (hp f)
  obtain ⟨t,history,tour⟩ := TourSwitchTranslationExceptional.sound _ after hp' n.rows w hit
  obtain ⟨neg,off⟩ := t
  obtain ⟨forward,original⟩ := restore cs w.2 _ history
  change neg=false at forward
  subst neg
  refine ⟨⟨n.scale,off⟩,ua,original,?_⟩
  exact (lap_eq n.scale off ua (p w.1)) ▸ tour

theorem complete (ts : Bool→Table (s+1)) (p : Bool→Equiv.Perm (Lane s)) (hp : ∀f,Stores (ts f) (p f))
    (cs : List (Layer s)) (units : ∀c∈cs,IsUnit c.scale) :
    (solve ts cs).isSome=true ↔ ∃ w, Valid p cs w := by
  constructor
  · intro yes
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨w,sound ts p hp cs units w hit⟩
  · rintro ⟨⟨f,fs⟩,⟨a,r⟩,unit,chosen,tour⟩
    have ua := scale_unit cs units
    obtain ⟨hA,original⟩ := normalize chosen
    change a=(compile cs).scale at hA
    subst a
    have hp' (g : Bool) := scaleTable_stores (compile cs).scale ua (ts g) (p g) (hp g)
    apply (TourSwitchTranslationExceptional.complete _ _ hp' _).2
    exact ⟨f,fs,_,original,(lap_eq _ r ua (p f)).symm ▸ tour⟩

theorem tests (ts : Bool→Table (s+1)) (cs : List (Layer s)) : (report ts cs).tests≤2*(s+1) :=
  TourSwitchTranslationExceptional.tests (fun f=>scaleTable (compile cs).scale (ts f)) (compile cs).rows

theorem indexed_work (ts : Bool→Table (s+1)) (cs : List (Layer s)) :
    (report ts cs).work ≤ 66*(s+1)*(cs.length+1)+180*(s+2)^3 := by
  let n:=compile cs
  have cost := TourSwitchTranslationExceptional.cubic (fun f=>scaleTable n.scale (ts f)) n.rows
  change _ ≤ 42*(s+1)*((compile cs).rows.length+1)+150*(s+2)^3 at cost
  rw [length] at cost
  change _+24*(cs.length+1)+20*(s+1)+8≤_
  nlinarith [Nat.zero_le (s*cs.length),Nat.zero_le (s^2),Nat.zero_le (s^3)]

def plain (cs : List (Layer s)) : Option (List Bool) :=
  let ids : Table (s+1) := Vector.ofFn id
  (solve (fun _=>ids) cs).map Prod.snd

theorem plain_iff (cs : List (Layer s)) (units : ∀c∈cs,IsUnit c.scale) :
    (plain cs).isSome=true ↔ ∃fs t, ∃unit : IsUnit t.scale, Chosen cs fs t ∧ (t.perm unit).IsCycleOn Set.univ := by
  have ids : ∀ f : Bool, Stores (TourSwitchMerge.initial (1 : Equiv.Perm (Lane s))) (1 : Equiv.Perm (Lane s)) :=
    fun _=>TourSwitchMerge.initial_stores _
  have main := complete _ _ ids cs units
  change (Option.map Prod.snd (solve (fun _=>TourSwitchMerge.initial 1) cs)).isSome=true ↔ _
  have eq (o : Option Witness) : (o.map Prod.snd).isSome=o.isSome := by cases o <;> rfl
  rw [eq,main]
  simp [Valid,Prod.exists]

end PhysicalPnp.TourSwitchAffineUnits
