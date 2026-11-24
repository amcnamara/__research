import PhysicalPnp.PermutationCycleGapReadout
import PhysicalPnp.TourSwitchPresentation

/-! Relabeling an amplitude transports its normalization, mean and energy
simultaneously. In particular all full permutation cycles on the same
number of labels have the same variational gap. -/
namespace PhysicalPnp.PermutationCycleGap

variable {V W : Type*} [Fintype V] [Fintype W]

theorem normSq_comp (e : V≃W) (f : W→ℂ) : normSq (fun x=>f (e x))=normSq f :=
  e.sum_comp (fun y=>‖f y‖^2)

theorem energy_comp (e : V≃W) (p : Equiv.Perm V) (f : W→ℂ) :
    energy p (fun x=>f (e x))=energy (e.permCongr p) f := by
  simpa only [energy,Equiv.permCongr_apply,Equiv.symm_apply_apply] using
    e.sum_comp (fun y=>‖f ((e.permCongr p) y)-f y‖^2)

private theorem values_pull (e : V≃W) (p : Equiv.Perm V) : values (e.permCongr p)⊆values p := by
  rintro _ ⟨f,zero,normalized,rfl⟩
  exact ⟨fun x=>f (e x),(e.sum_comp f).trans zero,(normSq_comp e f).trans normalized,energy_comp e p f⟩

theorem values_congr (e : V≃W) (p : Equiv.Perm V) : values (e.permCongr p)=values p := by
  have reverse := values_pull e.symm (e.permCongr p)
  have back : e.symm.permCongr (e.permCongr p)=p := e.permCongr.symm_apply_apply p
  rw [back] at reverse
  exact Set.Subset.antisymm (values_pull e p) reverse

theorem gap_congr (e : V≃W) (p : Equiv.Perm V) : gap (e.permCongr p)=gap p :=
  congrArg sInf (values_congr e p)

/-- Includes label sets of cardinality zero or one. -/
theorem cycle_conjugate (p : Equiv.Perm V) (q : Equiv.Perm W)
    (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ) (same : Fintype.card V=Fintype.card W) :
    ∃e : V≃W, e.permCongr p=q := by
  classical
  let e : V≃W := Fintype.equivOfCardEq same
  by_cases small : Fintype.card W≤1
  · haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp small
    exact ⟨e,Subsingleton.elim _ _⟩
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r:=e.permCongr p
  have hr : r.IsCycleOn Set.univ := (TourSwitchPresentation.conjugate_tour e p).2 hp
  have cycle (g : Equiv.Perm W) (h : g.IsCycleOn Set.univ) : g.IsCycle :=
    Equiv.Perm.isCycle_iff_exists_isCycleOn.2 ⟨Set.univ,Set.nontrivial_univ,h,fun _ _=>Set.mem_univ _⟩
  have support (g : Equiv.Perm W) (h : g.IsCycleOn Set.univ) : g.support=Finset.univ := by
    apply Finset.eq_univ_of_forall
    exact fun x=>Equiv.Perm.mem_support.mpr (h.apply_ne Set.nontrivial_univ (Set.mem_univ x))
  have conjugate : IsConj r q :=
    ((cycle r hr).isConj_iff (cycle q hq)).2 (by rw [support r hr,support q hq])
  obtain ⟨t,eq⟩ := isConj_iff.mp conjugate
  refine ⟨e.trans t,Equiv.ext (fun x=>?_)⟩
  rw [←eq]
  simp [r,Equiv.Perm.mul_apply]
  rfl

theorem cycle_gap_eq (p : Equiv.Perm V) (q : Equiv.Perm W)
    (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ) (same : Fintype.card V=Fintype.card W) :
    gap p=gap q := by
  obtain ⟨e,rfl⟩ := cycle_conjugate p q hp hq same
  exact (gap_congr e p).symm

end PhysicalPnp.PermutationCycleGap
