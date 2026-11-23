import PhysicalPnp.ConeLoaderVerifier
import PhysicalPnp.UnaryClock

/-! Exact decision and verification classes for deterministic finite local evolution on a line. -/

namespace PhysicalPnp

theorem local_device_inP (D : LocalDevice) (p : Polynomial ℕ) :
    InP (fun x => D.output x (p.eval x.length)) :=
  ConeLoader.clocked_local_inP D p (UnaryClock.polynomial_deadline p)

theorem inLocalP_iff_inP {L : Language} : InLocalP L ↔ InP L :=
  ⟨ConeLoader.local_subset_p_of_clocks UnaryClock.polynomial_deadline, p_subset_localP⟩

theorem inLocalNP_iff_inNP {L : Language} : InLocalNP L ↔ InNP L :=
  ⟨ConeLoader.localNP_subset_np_of_clocks UnaryClock.polynomial_pair_deadline, np_subset_localNP⟩

theorem p_equals_np_iff_local_classes_equal :
    PEqualsNP ↔ ∀ L : Language, InLocalP L ↔ InLocalNP L := by
  simp only [inLocalP_iff_inP, inLocalNP_iff_inNP, PEqualsNP]

theorem p_equals_np_iff_local_realization :
    PEqualsNP ↔ ∀ L : Language, InNP L → InLocalP L := by
  constructor
  · intro eq L h
    exact inLocalP_iff_inP.mpr ((eq L).mpr h)
  · intro localSolve L
    exact ⟨p_subset_np,fun mem => inLocalP_iff_inP.mp (localSolve L mem)⟩

/-- A separating physical readout lower bound must defeat every fixed finite device and
every polynomial deadline on some ordinary input. -/
theorem p_ne_np_iff_local_lower_bound :
    ¬ PEqualsNP ↔ ∃ L : Language, InNP L ∧ ∀ (D : LocalDevice) (p : Polynomial ℕ),
      ∃ x : Word, D.output x (p.eval x.length) ≠ L x := by
  classical
  rw [p_equals_np_iff_local_realization]
  simp only [InLocalP]
  push_neg
  rfl

end PhysicalPnp
