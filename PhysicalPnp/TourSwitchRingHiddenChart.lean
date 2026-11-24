import PhysicalPnp.TourSwitchRingBinding

/-! Walking the public root cycle from any of its members gives a full
numbering of the raw vertices. An exceptional physical layer can therefore
be moved to the front by trying the public roots in their recovered order. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchTranslation (Lane)
open TourSwitchAffineUnits (Coordinates)

private def placement (e : Fin n ≃ Vertex k s) (anchor : Fin (k+1)) (d : Fin (k+1)→Coordinates s) :
    Vertex k s ≃ Fin n where
  toFun v := e.symm (v.1+anchor,(d v.1).perm v.2)
  invFun v := let i := (e v).1-anchor; (i,(d i).perm.symm (e v).2)
  left_inv := by rintro ⟨i,a⟩; simp only [Equiv.apply_symm_apply,add_sub_cancel_right,Equiv.symm_apply_apply]
  right_inv := by intro v; simp

theorem owner_layer {o : Layout n} {e : Fin n ≃ Vertex k s} (cert : Certified A start o)
    (classes : ∀ i j, o.owner.get i=o.owner.get j ↔ (e i).1=(e j).1) (v : Fin n) :
    (e (o.owner.get v)).1=(e v).1 := (classes _ _).mp (cert.roots _ (cert.covers v))

theorem members_size {o : Layout n} {e : Fin n ≃ Vertex k s} (cert : Certified A start o)
    (classes : ∀ i j, o.owner.get i=o.owner.get j ↔ (e i).1=(e j).1)
    (r : Fin n) (hr : r∈o.layers) : (o.members r).card=s+1 := by
  let locate (a : Lane s) := e.symm ((e r).1,a)
  have inj : Function.Injective locate := fun _ _ h => congrArg Prod.snd (e.symm.injective h)
  have eq : o.members r=Finset.univ.image locate := by
    ext i
    simp only [Layout.members,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      have same := (classes i r).mp (h.trans (cert.roots r hr).symm)
      exact ⟨(e i).2, e.injective (by rw [show e (locate (e i).2)=((e r).1,(e i).2) from e.apply_symm_apply _]; exact Prod.ext same.symm rfl)⟩
    · rintro ⟨a,rfl⟩
      apply ((classes _ r).mpr _).trans (cert.roots r hr)
      change (e (e.symm ((e r).1,a))).1=(e r).1
      rw [e.apply_symm_apply]
  rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

private theorem named_linked {first second : Arrows k s} (steps : UnitSteps first second)
    (l : Fin (k+1)) (f : Bool) (src dst : Coordinates s) :
    TourSwitchExceptionalGraph.LinkedPair (fun g =>
      src.perm.trans ((offer first second l (f ^^ g)).trans dst.perm.symm)) := by
  right
  obtain ⟨d,transl⟩ := steps.either l f
  have eq : twist first second l f=(TourSwitchTranslation.Motion.mk false (d : Lane s)).perm := Equiv.ext transl
  have single : (twist first second l f).IsCycleOn Set.univ := by
    rw [eq,TourSwitchTranslation.rotation_iff,TourSwitchTranslation.inverse_iff]
    exact d.isUnit
  have conj := (TourSwitchPresentation.conjugate_tour src.perm.symm _).mpr single
  let p (g : Bool) := src.perm.trans ((offer first second l (f ^^ g)).trans dst.perm.symm)
  have agrees : (p false)⁻¹*p true = src.perm.symm.permCongr (twist first second l f) := by
    apply Equiv.ext
    intro a
    change src.perm.symm ((offer first second l (f ^^ false)).symm
      (dst.perm (dst.perm.symm (offer first second l (f ^^ true) (src.perm a)))))=
      src.perm.symm ((offer first second l f).symm (offer first second l (!f) (src.perm a)))
    simp only [Equiv.apply_symm_apply,Bool.xor_false,Bool.xor_true]
  exact agrees ▸ conj

theorem bind_hidden {o : Layout n} {e : Fin n ≃ Vertex k s} {first second : Arrows k s}
    (cert : Certified A start o) (classes : ∀ i j,o.owner.get i=o.owner.get j ↔ (e i).1=(e j).1)
    (oriented : ∀ l,∃f,OrientedAt o e first second l f) (steps : UnitSteps first second)
    (r : Fin n) (hr : r∈o.layers) :
    ∃ _ : Binding o (rootVector o r k) s, ∀ i : Fin (k+1), AffineAt first second (i+(e r).1) →
      (fit (asBank (assemble o (rootVector o r k) s) i)).isSome=true := by
  let rs := rootVector o r k
  choose flips align using oriented
  have nextSpace (v : Fin n) : (e (o.next v)).1=finRotate _ (e v).1 := by
    have h := congrArg Prod.fst (oriented_arrow (align (e v).1) false v rfl)
    exact (owner_layer cert classes (o.first.get v)).trans h
  have walk (t : ℕ) : (e (o.next^[t] r)).1=(t : Fin (k+1))+(e r).1 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply',nextSpace,ih,finRotate_succ_apply,Nat.cast_succ]
      abel
  have zone (i : Fin (k+1)) : (e (rs.get i)).1=i+(e r).1 := by
    simpa only [rs,rootVector_get,Fin.cast_val_eq_self] using walk i.val
  have following (i : Fin (k+1)) :
      (e (rs.get (finRotate _ i))).1=finRotate _ (e (rs.get i)).1 := by
    rw [zone,zone,finRotate_succ_apply,finRotate_succ_apply]
    abel
  have root (i : Fin (k+1)) : o.owner.get (rs.get i)=rs.get i := by
    rw [show rs=rootVector o r k from rfl,rootVector_get]
    cases i.val with
    | zero => exact cert.roots r hr
    | succ j => rw [Function.iterate_succ_apply']; exact cert.roots _ (cert.covers _)
  have inject : Function.Injective rs.get := fun i j h =>
    add_right_cancel ((zone i).symm.trans ((congrArg (fun v => (e v).1) h).trans (zone j)))
  have nodup : rs.toList.Nodup := by
    have eq : List.ofFn rs.get=rs.toList := by
      apply List.ext_getElem
      · simp only [List.length_ofFn,Vector.length_toList]
      · intro j hj hj'
        rw [List.getElem_ofFn]
        rfl
    rw [←eq]
    exact List.nodup_ofFn_ofInjective inject
  choose d named using fun i : Fin (k+1) => lane_coordinates (fun l => ⟨flips l,align l⟩) steps (rs.get i)
  let E := placement e (e r).1 d
  have site (i : Fin (k+1)) (a : Lane s) : e (E (i,a))=(i+(e r).1,(d i).perm a) := e.apply_symm_apply _
  let actual (i : Fin (k+1)) (g : Bool) :=
    (d i).perm.trans ((offer first second (e (rs.get i)).1 (flips (e (rs.get i)).1 ^^ g)).trans (d (finRotate _ i)).perm.symm)
  refine ⟨⟨E,actual,?_,?_,nodup,?_,?_⟩,?_⟩
  · intro i a
    exact e.injective ((site i a).trans (by rw [named i a,zone i]))
  · intro i a
    exact ((classes _ _).mpr ((congrArg Prod.fst (site i a)).trans (zone i).symm)).trans (root i)
  · intro i a g
    apply e.injective
    have at_ := (congrArg Prod.fst (site i a)).trans (zone i).symm
    rw [oriented_arrow (align _) g _ at_,site,site]
    apply Prod.ext
    · exact (following i).symm.trans (zone _)
    · simp [actual]
  · intro i
    exact named_linked steps _ _ _ _
  · intro i affine
    rw [assembled]
    exact captured_affine (named i) (named _) (following i) (align _) ((zone i).symm ▸ affine)

end PhysicalPnp.TourSwitchRingDiscovery
