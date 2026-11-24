import PhysicalPnp.TourSwitchTranslationGraph
import Mathlib.Algebra.Group.Units.Basic

/-! A layer has a common modular multiplier and two offsets. Pushing the
suffix multipliers to the beginning of the run produces pure translations,
with exactly the original flag order. The computation of this normal form
does not require inverses. Unit hypotheses guarantee physical permutations. -/
namespace PhysicalPnp.TourSwitchAffineUnits

open TourSwitchTranslation (Lane)

structure Layer (s : ℕ) where
  scale : Lane s
  first : Lane s
  second : Lane s
  deriving DecidableEq

structure Motion (s : ℕ) where
  scale : Lane s
  offset : Lane s
  deriving DecidableEq

def Layer.pick (l : Layer s) (f : Bool) := if f then l.second else l.first
def Layer.motion (l : Layer s) (f : Bool) : Motion s := ⟨l.scale,l.pick f⟩
def Motion.apply (t : Motion s) (x : Lane s) := t.scale*x+t.offset
def one (s : ℕ) : Motion s := ⟨1,0⟩
def followed (t u : Motion s) : Motion s := ⟨u.scale*t.scale,u.scale*t.offset+u.offset⟩

theorem followed_apply (t u : Motion s) (x : Lane s) :
    (followed t u).apply x=u.apply (t.apply x) := by simp [followed,Motion.apply]; ring

noncomputable def dilation (a : Lane s) (unit : IsUnit a) : Equiv.Perm (Lane s) :=
  Equiv.ofBijective (a*·) (IsUnit.isUnit_iff_mulLeft_bijective.mp unit)

@[simp] theorem dilation_apply (a : Lane s) (ha : IsUnit a) (i : Lane s) : dilation a ha i=a*i := rfl

noncomputable def Motion.perm (t : Motion s) (unit : IsUnit t.scale) : Equiv.Perm (Lane s) :=
  (dilation t.scale unit).trans (Equiv.addRight t.offset)

@[simp] theorem Motion.perm_apply (t : Motion s) (unit : IsUnit t.scale) (x : Lane s) :
    t.perm unit x=t.scale*x+t.offset := rfl

inductive Chosen : List (Layer s) → List Bool → Motion s → Prop
  | nil : Chosen [] [] (one s)
  | cons (f : Bool) (rest : Chosen cs fs t) : Chosen (c::cs) (f::fs) (followed (c.motion f) t)

theorem Chosen.unique (a : Chosen cs fs t) (b : Chosen cs fs u) : t=u := by
  induction a generalizing u with
  | nil => cases b; rfl
  | cons f h ih => cases b with | cons _ ht => rw [ih ht]

structure Normal (s : ℕ) where
  scale : Lane s
  rows : List (TourSwitchTranslation.Layer s)

def row (a : Lane s) (c : Layer s) : TourSwitchTranslation.Layer s :=
  TourSwitchTranslation.rotation (a*c.first,a*c.second)

def compile : List (Layer s) → Normal s
  | [] => ⟨1,[]⟩
  | c::cs =>
    let t := compile cs
    ⟨t.scale*c.scale,row t.scale c :: t.rows⟩

theorem row_pick (a : Lane s) (c : Layer s) (f : Bool) : (row a c).pick f=a*c.pick f := by cases f <;> rfl

@[simp] theorem length (cs : List (Layer s)) : (compile cs).rows.length=cs.length := by
  induction cs with | nil => rfl | cons c cs ih => simpa [compile] using congrArg Nat.succ ih

theorem scale_unit (cs : List (Layer s)) (units : ∀c∈cs,IsUnit c.scale) : IsUnit (compile cs).scale := by
  induction cs with
  | nil => exact isUnit_one
  | cons c cs ih => exact (ih (fun t ht=>units t (List.mem_cons_of_mem _ ht))).mul (units c List.mem_cons_self)

theorem normalize (chosen : Chosen cs fs t) : t.scale=(compile cs).scale ∧
    TourSwitchTranslation.Chosen (compile cs).rows fs ⟨false,t.offset⟩ := by
  induction chosen with
  | nil => exact ⟨rfl,.nil⟩
  | @cons cs fs t c f rest ih =>
    obtain ⟨scale,old⟩ := ih
    refine ⟨congrArg (· * c.scale) scale,?_⟩
    have next := TourSwitchTranslation.Chosen.cons (c:=row (compile cs).scale c) f old
    convert next using 1
    change (TourSwitchTranslation.Motion.mk false (t.scale*c.pick f+t.offset)) =
      ⟨false,(row (compile cs).scale c).pick f+t.offset⟩
    rw [scale,row_pick]

theorem restore (cs : List (Layer s)) (fs : List Bool) (t : TourSwitchTranslation.Motion s)
    (chosen : TourSwitchTranslation.Chosen (compile cs).rows fs t) :
    t.negative=false ∧ Chosen cs fs ⟨(compile cs).scale,t.offset⟩ := by
  induction cs generalizing fs t with
  | nil =>
    change TourSwitchTranslation.Chosen [] fs t at chosen
    cases chosen; exact ⟨rfl,.nil⟩
  | cons c cs ih =>
    change TourSwitchTranslation.Chosen (row (compile cs).scale c :: (compile cs).rows) fs t at chosen
    cases chosen with
    | @cons _ fs t _ f old =>
      obtain ⟨positive,orig⟩ := ih fs t old
      constructor
      · change (false ^^ t.negative)=false
        rw [positive]; rfl
      · have next:=Chosen.cons (c:=c) f orig
        convert next using 1
        change Motion.mk _ (TourSwitchTranslation.signed t.negative ((row (compile cs).scale c).pick f)+t.offset)
          = ⟨_,(compile cs).scale*c.pick f+t.offset⟩
        rw [positive,row_pick]
        rfl

/-- The common multiplier and the outcome of every flag history, including
histories which happen to have the same offset, are preserved. -/
theorem chosen_iff (cs : List (Layer s)) (fs : List Bool) (t : Motion s) : Chosen cs fs t ↔
    t.scale=(compile cs).scale ∧ TourSwitchTranslation.Chosen (compile cs).rows fs ⟨false,t.offset⟩ := by
  refine ⟨normalize,?_⟩
  rintro ⟨h,history⟩
  obtain ⟨a,b⟩ := t
  change a=_ at h
  subst a
  exact (restore _ _ _ history).2

end PhysicalPnp.TourSwitchAffineUnits
