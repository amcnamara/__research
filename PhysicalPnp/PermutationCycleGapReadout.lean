import PhysicalPnp.PermutationCycleGapMode

/-! A variational gap for the explicit permutation energy. A measurement
with uniform absolute error at most one quarter of the guaranteed
connected gap decides whether all labels lie in one orbit. -/
namespace PhysicalPnp.PermutationCycleGap

variable {V : Type*} [Fintype V]

def values (p : Equiv.Perm V) : Set ℝ :=
  {e | ∃ f : V→ℂ, (∑ x, f x)=0 ∧ normSq f=1 ∧ energy p f=e}

noncomputable def gap (p : Equiv.Perm V) : ℝ := sInf (values p)

theorem values_nonempty (p : Equiv.Perm V) (size : 2≤Fintype.card V) : (values p).Nonempty := by
  obtain ⟨f,zero,normalized⟩ := mean_zero_state (V:=V) size
  exact ⟨_,f,zero,normalized,rfl⟩

theorem values_bounded (p : Equiv.Perm V) : BddBelow (values p) := by
  refine ⟨0,?_⟩
  rintro _ ⟨f,_,_,rfl⟩
  exact energy_nonneg p f

theorem gap_le_test (p : Equiv.Perm V) (f : V→ℂ) (zero : ∑x,f x=0) (normalized : normSq f=1) :
    gap p≤energy p f :=
  csInf_le (values_bounded p) (show energy p f∈values p from ⟨f,zero,normalized,rfl⟩)

theorem gap_nonneg (p : Equiv.Perm V) (size : 2≤Fintype.card V) : 0≤gap p := by
  apply le_csInf (values_nonempty p size)
  rintro _ ⟨f,_,_,rfl⟩
  exact energy_nonneg p f

theorem disconnected_gap (p : Equiv.Perm V) (disconnected : ¬p.IsCycleOn Set.univ) :
    gap p=0 := by
  obtain ⟨f,zero,normalized,ground⟩ := disconnected_mode p disconnected
  have hit : (0:ℝ)∈values p := ⟨f,zero,normalized,ground⟩
  refine le_antisymm (csInf_le (values_bounded p) hit) (le_csInf ⟨_,hit⟩ ?_)
  rintro _ ⟨g,_,_,rfl⟩
  exact energy_nonneg p g

theorem connected_gap (p : Equiv.Perm V) (connected : p.IsCycleOn Set.univ) (size : 2≤Fintype.card V) :
    1/(Fintype.card V:ℝ)^2≤gap p := by
  apply le_csInf (values_nonempty p size)
  rintro _ ⟨f,zero,normalized,rfl⟩
  exact excitation p connected f zero normalized (by omega)

/-- This is a guarantee for a supplied absolute-error estimate of the
variational gap. The theorem does not implement a gap measurement. -/
theorem readout (p : Equiv.Perm V) (size : 2≤Fintype.card V) (observation : ℝ)
    (error : |observation-gap p|≤(1/(Fintype.card V:ℝ)^2)/4) :
    (1/(Fintype.card V:ℝ)^2)/2<observation ↔ p.IsCycleOn Set.univ := by
  let q : ℝ := 1/(Fintype.card V:ℝ)^2
  have npos : 0<(Fintype.card V:ℝ) := by exact_mod_cast (show 0<Fintype.card V by omega)
  have positive : 0<q := by dsimp [q]; positivity
  change |observation-gap p|≤q/4 at error
  change q/2<observation ↔ _
  obtain ⟨lo,hi⟩ := abs_le.mp error
  constructor
  · intro live
    by_contra bad
    rw [disconnected_gap p bad] at hi
    linarith
  · intro ok
    have lower : q≤gap p := connected_gap p ok size
    linarith

end PhysicalPnp.PermutationCycleGap
