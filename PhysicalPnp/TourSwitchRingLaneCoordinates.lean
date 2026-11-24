import PhysicalPnp.TourSwitchRingDiscoveryRelative
import PhysicalPnp.TourSwitchAffineUnitsCoordinates

/-! Number the lanes by walking the observed relative cycle. If the hidden
relative action is translation by a unit at each layer, these computed
numbers are affine coordinates in the hidden cyclic lane group. Origins,
increments and orientation may differ at every layer. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchAffineUnits (Coordinates)
open TourSwitchTranslation (Lane)

def UnitSteps (first second : Arrows k s) : Prop :=
  ∀ l, ∃ d : (Lane s)ˣ, ∀ a, twist first second l false a=a+(d : Lane s)

theorem UnitSteps.genuine {first second : Arrows k s} (h : UnitSteps first second) :
    Genuine first second := by
  intro l
  obtain ⟨d,step⟩ := h l
  have eq : twist first second l false=(TourSwitchTranslation.Motion.mk false (d : Lane s)).perm :=
    Equiv.ext step
  change (twist first second l false).IsCycleOn Set.univ
  rw [eq,TourSwitchTranslation.rotation_iff,TourSwitchTranslation.inverse_iff]
  exact d.isUnit

theorem UnitSteps.either {first second : Arrows k s} (h : UnitSteps first second)
    (l : Fin (k+1)) (f : Bool) : ∃ d : (Lane s)ˣ, ∀ a, twist first second l f a=a+(d : Lane s) := by
  obtain ⟨d,step⟩ := h l
  cases f with
  | false => exact ⟨d,step⟩
  | true =>
    refine ⟨-d,fun a => ?_⟩
    rw [twist_true]
    change (twist first second l false).symm a=a+(-(d : Lane s))
    have back := step ((twist first second l false).symm a)
    rw [Equiv.apply_symm_apply] at back
    exact ((add_neg_cancel_right ((twist first second l false).symm a) (d : Lane s)).symm).trans
      (congrArg (· + (-(d : Lane s))) back.symm)

def lane (o : Layout n) (r : Fin n) (a : Lane s) : Fin n := o.relative.get^[a.val] r

def Names (o : Layout n) (r : Fin n) (e : Fin n ≃ Vertex k s) (d : Coordinates s) : Prop :=
  ∀ a : Lane s, e (lane o r a)=((e r).1,d.perm a)

theorem lane_coordinates {o : Layout n} {e : Fin n ≃ Vertex k s} {first second : Arrows k s}
    (oriented : ∀ l, ∃ f, OrientedAt o e first second l f) (steps : UnitSteps first second) (r : Fin n) :
    ∃ d : Coordinates s, Names o r e d := by
  let l := (e r).1
  obtain ⟨f,align⟩ := oriented l
  obtain ⟨d,shift⟩ := steps.either l f
  refine ⟨⟨d,(e r).2⟩,fun a => ?_⟩
  have advance (v : Fin n) (same : (e v).1=l) :
      e (o.relative.get v)=(l,(e v).2+(d : Lane s)) := by
    have location : e.symm (l,(e v).2)=v := e.injective (by rw [e.apply_symm_apply]; exact Prod.ext same.symm rfl)
    simpa only [location,shift] using (align (e v).2).2.2
  have walk (t : ℕ) : e (o.relative.get^[t] r)=(l,(d : Lane s)*(t : Lane s)+(e r).2) := by
    induction t with
    | zero => simp [l]
    | succ t ih =>
      have at_ := congrArg Prod.fst ih
      rw [Function.iterate_succ_apply',advance _ at_,ih]
      simp only [Nat.cast_succ,mul_add,mul_one,Prod.mk.injEq,true_and]
      abel
  simpa only [lane,Fin.cast_val_eq_self,Coordinates.at_site] using walk a.val

/-- Each table stores one physical name per position in the relative cycle. -/
def laneVector (o : Layout n) (r : Fin n) (s : ℕ) : Vector (Fin n) (s+1) :=
  ⟨(List.iterate o.relative.get r (s+1)).toArray,by simp⟩

theorem laneVector_get (o : Layout n) (r : Fin n) (a : Lane s) : (laneVector o r s).get a=lane o r a := by
  change (List.iterate o.relative.get r (s+1)).toArray[a.val]=_
  rw [List.getElem_toArray]
  exact List.getElem_iterate ..

/-- Look up one matching's actual target in the next layer's lane array.
The default zero only applies to an absent physical target. -/
def lookup (dst : Vector (Fin n) (s+1)) (v : Fin n) : Lane s :=
  ((List.finRange (s+1)).find? (fun j => dst.get j == v)).getD 0

theorem lookup_eq {dst : Vector (Fin n) (s+1)} (inj : Function.Injective dst.get) {j : Lane s}
    {v : Fin n} (eq : dst.get j=v) : lookup dst v=j := by
  unfold lookup
  cases h : (List.finRange (s+1)).find? (fun a => dst.get a == v) with
  | none => exact False.elim (List.find?_eq_none.mp h _ (List.mem_finRange j) (by simp [eq]))
  | some a => exact inj ((beq_iff_eq.mp (List.find?_some (p:=fun a => dst.get a == v) h)).trans eq.symm)

def tables (o : Layout n) (r t : Fin n) (s : ℕ) : Bool → TourSwitchMerge.Table (s+1) :=
  let src := laneVector o r s
  let dst := laneVector o t s
  fun f => Vector.ofFn (fun a => lookup dst (o.arrow f (src.get a)))

theorem tables_get (o : Layout n) (r t : Fin n) (s : ℕ) (f : Bool) (a : Lane s) :
    (tables o r t s f).get a=lookup (laneVector o t s) (o.arrow f (lane o r a)) := by
  have cell {m : ℕ} (g : Fin m → Lane s) (j : Fin m) : (Vector.ofFn g).get j=g j := by simp [Vector.get]
  exact (cell _ a).trans (congrArg (fun u => lookup (laneVector o t s) (o.arrow f u)) (laneVector_get o r a))

theorem oriented_arrow {o : Layout n} {e : Fin n ≃ Vertex k s} {first second : Arrows k s}
    {l : Fin (k+1)} {flip : Bool} (h : OrientedAt o e first second l flip) (f : Bool) (v : Fin n)
    (atLayer : (e v).1=l) :
    e (o.arrow f v)=(finRotate _ l,offer first second l (flip ^^ f) (e v).2) := by
  have eq : e.symm (l,(e v).2)=v := e.injective (by rw [e.apply_symm_apply]; exact Prod.ext atLayer.symm rfl)
  cases f
  · simpa [Layout.arrow,eq] using (h (e v).2).1
  · simpa [Layout.arrow,eq] using (h (e v).2).2.1

/-- Each numeric target table is the hidden matching between its actual
incoming and outgoing coordinates, even for an arbitrary exceptional map. -/
theorem tables_stores {o : Layout n} {e : Fin n ≃ Vertex k s} {first second : Arrows k s}
    {r t : Fin n} {src dst : Coordinates s} (from_ : Names o r e src) (to_ : Names o t e dst)
    (next : (e t).1=finRotate _ (e r).1) {flip : Bool} (align : OrientedAt o e first second (e r).1 flip)
    (f : Bool) :
    TourSwitchMerge.Stores (tables o r t s f)
      (src.perm.trans ((offer first second (e r).1 (flip ^^ f)).trans dst.perm.symm)) := by
  intro a
  rw [tables_get]
  apply lookup_eq
  · intro i j same
    simp only [laneVector_get] at same
    exact dst.perm.injective (congrArg Prod.snd ((to_ i).symm.trans ((congrArg e same).trans (to_ j))))
  · rw [laneVector_get]
    apply e.injective
    have at_ := congrArg Prod.fst (from_ a)
    rw [to_, oriented_arrow align f _ at_,from_ a,next]
    simp

end PhysicalPnp.TourSwitchRingDiscovery
