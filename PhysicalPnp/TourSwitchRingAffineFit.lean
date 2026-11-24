import PhysicalPnp.TourSwitchRingLaneCoordinates
import PhysicalPnp.TourSwitchAffineUnitsSearch

/-! Three indexed values determine the only possible common affine slope
and both offsets. The reader then tests both entire dense tables and the
unit condition. Unknown hidden coordinate changes do not affect this test. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchTranslation (Lane inverseTest)
open TourSwitchAffineUnits (Layer Coordinates)
open TourSwitchMerge (Table)

abbrev PairTables (s : ℕ) := Bool → Table (s+1)

def Fits (t : PairTables s) (c : Layer s) : Prop :=
  ∀ f a, (t f).get a = (c.motion f).apply a

def inferLayer (t : PairTables s) : Layer s :=
  ⟨(t false).get 1-(t false).get 0,(t false).get 0,(t true).get 0⟩

theorem infer_eq {t : PairTables s} {c : Layer s} (h : Fits t c) : inferLayer t=c := by
  cases c
  unfold Fits at h
  simp [inferLayer,h,TourSwitchAffineUnits.Layer.motion,TourSwitchAffineUnits.Layer.pick,
    TourSwitchAffineUnits.Motion.apply]

def fit (t : PairTables s) : Option (Layer s) :=
  let c := inferLayer t
  if inverseTest c.scale && [false,true].all (fun f => (List.finRange (s+1)).all (fun a =>
    (t f).get a == (c.motion f).apply a)) then some c else none

theorem fit_iff (t : PairTables s) (c : Layer s) :
    fit t=some c ↔ IsUnit c.scale ∧ Fits t c := by
  have check (u : Layer s) : ([false,true].all (fun f => (List.finRange (s+1)).all (fun a =>
    (t f).get a == (u.motion f).apply a)))=true ↔ Fits t u := by
    simp only [List.all_eq_true,beq_iff_eq,List.mem_finRange,true_implies]
    constructor
    · intro h f; cases f <;> exact h _ (by simp)
    · intro h f _; exact h f
  unfold fit
  dsimp only
  split
  next yes =>
    rw [Bool.and_eq_true,TourSwitchTranslation.inverse_iff,check] at yes
    exact ⟨fun h => Option.some.inj h ▸ yes,fun h => congrArg some (infer_eq h.2)⟩
  next no =>
    constructor
    · intro h; contradiction
    · intro h
      apply False.elim
      apply no
      rw [Bool.and_eq_true,TourSwitchTranslation.inverse_iff,check,infer_eq h.2]
      exact h

private def invChart (c : Coordinates s) : Coordinates s :=
  ⟨c.factor⁻¹,-((c.factor⁻¹ : (Lane s)ˣ) : Lane s)*c.offset⟩

private theorem invChart_perm (c : Coordinates s) : (invChart c).perm=c.perm.symm := by
  apply Equiv.ext
  intro a
  apply c.perm.injective
  rw [Equiv.apply_symm_apply]
  change (c.factor : Lane s)*(((c.factor⁻¹ : (Lane s)ˣ) : Lane s)*a+
    (-((c.factor⁻¹ : (Lane s)ˣ) : Lane s))*c.offset)+c.offset=a
  have cancel := Units.mul_inv c.factor
  linear_combination (a-c.offset)*cancel

def OrientedLayer (c : Layer s) (flip : Bool) : Layer s :=
  if flip then ⟨c.scale,c.second,c.first⟩ else c

private theorem oriented_apply (c : Layer s) (flip f : Bool) (a : Lane s) :
    ((OrientedLayer c flip).motion f).apply a=(c.motion (flip ^^ f)).apply a := by
  cases flip <;> cases f <;> rfl

def AffineAt (first second : Arrows k s) (l : Fin (k+1)) : Prop :=
  ∃ c : Layer s, IsUnit c.scale ∧ ∀ f a, offer first second l f a=(c.motion f).apply a

/-- Both arrows of every affine layer pass the concrete coefficient fit,
even with independently flipped matchings, arbitrary layer origins and
different unit generators at the source and target. -/
theorem captured_affine {o : Layout n} {e : Fin n ≃ Vertex k s} {first second : Arrows k s}
    {r t : Fin n} {src dst : Coordinates s} (from_ : Names o r e src) (to_ : Names o t e dst)
    (next : (e t).1=finRotate _ (e r).1) {flip : Bool} (align : OrientedAt o e first second (e r).1 flip)
    (affine : AffineAt first second (e r).1) : (fit (tables o r t s)).isSome=true := by
  obtain ⟨c,unit,h⟩ := affine
  let c' := TourSwitchAffineUnits.reindex (invChart src) (invChart dst) (OrientedLayer c flip)
  refine Option.isSome_iff_exists.mpr ⟨c',(fit_iff _ _).mpr ⟨?_,fun f a => ?_⟩⟩
  · apply (TourSwitchAffineUnits.reindex_admissible ..).mpr
    cases flip <;> exact unit
  · have store := tables_stores from_ to_ next align f a
    have eq := TourSwitchAffineUnits.reindex_apply (invChart src) (invChart dst) (OrientedLayer c flip) f (src.perm a)
    rw [invChart_perm,Equiv.symm_apply_apply,invChart_perm,oriented_apply] at eq
    rw [store,Equiv.trans_apply,Equiv.trans_apply,h]
    exact eq.symm

end PhysicalPnp.TourSwitchRingDiscovery
