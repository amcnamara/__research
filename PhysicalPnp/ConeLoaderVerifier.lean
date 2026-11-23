import PhysicalPnp.ConeLoader

/-! Bounded certificates supplied on the same raw tape to uniform local and tape verifiers. -/

namespace PhysicalPnp

/-- A finite local device reads the public word and a polynomially bounded binary certificate.
One clock polynomial for the public input length sets the readout time on every pair. -/
def InLocalNP (L : Language) : Prop :=
  ∃ (D : LocalDevice) (s p : Polynomial ℕ), ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length ≤ s.eval x.length ∧
      D.read (evolve D.tick (Verification.loadPair D x w) (p.eval x.length) 0) = true

theorem np_subset_localNP {L : Language} (mem : InNP L) : InLocalNP L := by
  obtain ⟨V,s,p,localSpec⟩ := Verification.np_has_local_histories mem
  refine ⟨V.device,s,p,fun x => (localSpec x).trans ?_⟩
  exact exists_congr fun w => and_congr_right fun _ => Verification.checked_observation_iff
    V.signalRule (Verification.loadPair V.device x w) V.device.read (p.eval x.length) 0 true

namespace ConeLoader

/-- One compiled verifier halts with the correct local output on *all* raw pairs, including
certificates exceeding the eventual language's chosen witness bound. -/
theorem paired_machine (D : LocalDevice) (e : D.State ≃ Fin k) (p : Polynomial ℕ)
    (deadline : PairDeadline p) :
    ∃ (M : Machine) (q : Polynomial ℕ), ∀ x w : Word,
      (M.run (M.initial x w) (q.eval x.length)).control =
        .halt (D.read (evolve D.tick (Verification.loadPair D x w) (p.eval x.length) 0)) := by
  obtain ⟨C,b,clock⟩ := deadline
  refine ⟨compiler C D e,1+b+2+(p+1)*(p+2), fun x w => ?_⟩
  obtain ⟨u,ub,a,halt,pos⟩ := clock x w
  obtain ⟨m,mu,done⟩ := raw_verifier C D e x w (p.eval x.length) u a halt pos
  apply (compiler C D e).halt_persists _ _ done
  simp [TapeSweep.steps]
  omega

theorem localNP_subset_np_of_clocks (clocks : ∀ p : Polynomial ℕ, PairDeadline p)
    {L : Language} (localMem : InLocalNP L) : InNP L := by
  classical
  obtain ⟨D,s,p,spec⟩ := localMem
  letI : Fintype D.State := D.finiteState
  obtain ⟨M,q,works⟩ := paired_machine D (Fintype.equivFin D.State) p (clocks p)
  refine ⟨M,s,q,fun x w _ => ⟨_,works x w⟩,fun x => (spec x).trans ?_⟩
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  rw [works]
  exact ⟨congrArg Control.halt, Control.halt.inj⟩

end ConeLoader

end PhysicalPnp
