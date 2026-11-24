import PhysicalPnp.TourSwitchRingDiscovery

/-! Test the quotient cycle without a chart. Every source class must have
one destination class. The proposed walk must cover the roots once and
return to its start. These checks use only parsed vertex numbers. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open Equiv Equiv.Perm
open TourSwitchParse (Board Matrix Directory Represents)

variable {B : Board n} (D : Directory B)

def Uniform : Prop := ∀ i, nextRoot D i=nextRoot D (D.root i)

def validate (start : Fin n) : Bool :=
  let roots := D.roots
  let rs := List.iterate (nextRoot D) (D.root start) roots.length
  (List.finRange n).all (fun i => nextRoot D i == nextRoot D (D.root i)) &&
    rs.isPerm roots && (nextRoot D)^[roots.length] (D.root start) == D.root start

theorem validate_iff (start : Fin n) : validate D start=true ↔ Uniform D ∧
    (order D start).Perm D.roots ∧ (nextRoot D)^[D.roots.length] (D.root start)=D.root start := by
  simp [validate,Uniform,order,List.isPerm_iff,and_assoc]

private theorem root_iter (start : Fin n) (t : ℕ) :
    D.root ((nextRoot D)^[t] (D.root start))=(nextRoot D)^[t] (D.root start) := by
  cases t with
  | zero => exact D.root_root start
  | succ t => simp [Function.iterate_succ_apply',nextRoot]

theorem order_root (start r : Fin n) (mem : r∈order D start) : r∈D.roots := by
  obtain ⟨t,_,rfl⟩ := List.mem_iterate.mp mem
  exact (D.mem_roots _).mpr (root_iter D start t)

/-- A bounded array of positions, starting with a member of a full orbit,
lists each element exactly once. This applies to layers and to lanes. -/
theorem orbit_list {α : Type*} [DecidableEq α] (p : Perm α) (s : Finset α)
    (full : p.IsCycleOn (s : Set α)) {start : α} (member : start∈s) :
    let orbit := List.iterate p start s.card
    orbit.Nodup ∧ orbit.toFinset=s ∧ p^[s.card] start=start := by
  let orbit := List.iterate p start s.card
  have same : orbit.toFinset=s := by
    ext a
    simp only [List.mem_toFinset,orbit,List.mem_iterate,Equiv.Perm.iterate_eq_pow]
    constructor
    · rintro ⟨t,lt,rfl⟩
      clear lt
      induction t with
      | zero => exact member
      | succ t ih => rw [pow_succ',mul_apply]; exact full.1.mapsTo ih
    · intro ha
      obtain ⟨t,lt,eq⟩ := full.exists_pow_eq member ha
      exact ⟨t,lt,eq.symm⟩
  have nd : orbit.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(orbit : Multiset α))).mp
    change orbit.toFinset.card=orbit.length
    simp [same,orbit,List.length_iterate]
  exact ⟨nd,same,by rw [Equiv.Perm.iterate_eq_pow]; exact full.pow_card_apply member⟩

variable {A : Matrix n} {e : Fin n ≃ Vertex k s} {first second : Arrows k s}

theorem validate_genuine (spec : Represents B A) (model : Presents A e first second)
    (genuine : Genuine first second) (start : Fin n) : validate D start=true := by
  have roots := root_count D spec model genuine
  have represented := roots_iff D spec model genuine
  have geometry := order_geometry D spec model genuine start
  let l := (e start).1
  have rot : (finRotate (k+1)).IsCycleOn (Finset.univ : Finset (Fin (k+1))) := by
    simpa using TourSwitchSAT.rotation_cycle (k+1)
  have visits := orbit_list (finRotate (k+1)) Finset.univ rot (Finset.mem_univ l)
  simp only [Finset.card_univ,Fintype.card_fin] at visits
  apply (validate_iff D start).mpr
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have same := (represented (nextRoot D i) (nextRoot D (D.root i))).mpr (by
      rw [next_layer D spec model genuine,next_layer D spec model genuine,root_layer D spec model genuine])
    simpa only [nextRoot,Directory.root_root] using same
  · have nd := List.Nodup.of_map (fun i => (e i).1) (geometry ▸ visits.1)
    apply (List.perm_ext_iff_of_nodup nd D.roots_nodup).mpr
    intro r
    refine ⟨order_root D start r,fun hr => ?_⟩
    have inside : (e r).1 ∈ (order D start).map (fun i => (e i).1) := by
      rw [geometry, ←List.mem_toFinset, visits.2.1]
      exact Finset.mem_univ _
    obtain ⟨j,hj,layer⟩ := List.mem_map.mp inside
    have same := (represented j r).mpr layer
    rw [(D.mem_roots _).mp (order_root D start j hj),(D.mem_roots _).mp hr] at same
    exact same ▸ hj
  · have proj (t : ℕ) : (e ((nextRoot D)^[t] (D.root start))).1=(finRotate (k+1))^[t] l := by
      induction t with
      | zero => exact root_layer D spec model genuine start
      | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',next_layer D spec model genuine,ih]
    have same := (represented ((nextRoot D)^[D.roots.length] (D.root start)) start).mpr (by
      rw [proj, roots]; exact visits.2.2)
    rwa [root_iter] at same

def fiber (D : Directory B) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => D.root i=r)

@[simp] theorem mem_fiber (r i : Fin n) : i∈fiber D r ↔ D.root i=r := by simp [fiber]

theorem fiber_cycle (r : Fin n) : B.switch.IsCycleOn (fiber D r : Set (Fin n)) := by
  constructor
  · refine ⟨fun i hi => ?_, B.switch.injective.injOn, fun i hi => ?_⟩
    · simpa only [Finset.mem_coe,mem_fiber,Directory.root_next] using hi
    · exact ⟨B.switch.symm i, by simpa only [Finset.mem_coe, mem_fiber, Directory.root_prev] using hi,
        B.switch.apply_symm_apply i⟩
  · intro i hi j hj
    exact (D.same i j).mpr (((mem_fiber D r i).mp hi).trans ((mem_fiber D r j).mp hj).symm)

private def quotient (r : D.Root) : D.Root := D.atRoot (B.base r.val)

private theorem quotient_injective (uniform : Uniform D) : Function.Injective (quotient D) := by
  apply Finite.injective_iff_surjective.mpr
  intro r
  refine ⟨D.atRoot (B.base.symm r.val),Subtype.ext ?_⟩
  change nextRoot D (D.root (B.base.symm r.val))=r.val
  rw [←uniform, nextRoot, B.base.apply_symm_apply]
  exact (D.mem_roots _).mp (List.mem_toFinset.mp r.property)

/-- The first actual matching transports each entire group bijectively to
its next group. The second matching first permutes that source group by
the full relative cycle. Thus all groups of a successful ring have equal size. -/
def transport (uniform : Uniform D) (r : D.Root) : (fiber D r : Type) ≃ (fiber D (nextRoot D r) : Type) where
  toFun x := ⟨B.base x, (mem_fiber D _ _).mpr ((uniform x).trans (congrArg (nextRoot D) ((mem_fiber D _ _).mp x.property)))⟩
  invFun y :=
    let i := B.base.symm y.val
    have h : quotient D (D.atRoot i) = quotient D r := Subtype.ext (by
      change nextRoot D (D.root i)=nextRoot D r
      rw [←uniform]
      simpa only [nextRoot,i,B.base.apply_symm_apply] using (mem_fiber D _ _).mp y.property)
    ⟨i, (mem_fiber D _ _).mpr (congrArg Subtype.val (quotient_injective D uniform h))⟩
  left_inv x := Subtype.ext (B.base.symm_apply_apply x.val)
  right_inv y := Subtype.ext (B.base.apply_symm_apply y.val)

end PhysicalPnp.TourSwitchRingDiscovery
