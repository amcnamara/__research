import PhysicalPnp.HistoryWriterLogicalCorrect
import PhysicalPnp.HistoryWriterNative
import PhysicalPnp.BinarySATMembership

/-! A native polynomial-time many-one reduction for every bounded verifier
to the repository's ordinary binary SAT language. The writer emits the
tuple-named formula whose complete parsed semantics are proved in Logical. -/
namespace PhysicalPnp.HistoryWriter.Reduction

/-- Extra time holds the entire input and bounded certificate inside the
initial window. The origin verdict is read at twice this runtime plus one. -/
def output (V : Machine) (s t : Polynomial ℕ) (x : Word) : Word :=
  let n := x.length
  let w := s.eval n
  let v := t.eval n
  Logical.file V.device (HistoryCNF.siteIndex V) x w (2*(v+n+w+1)+1) (2*v+n+w+3)

theorem writes (V : Machine) (s t : Polynomial ℕ) : MachineReduction.Writes (output V s t) :=
  Native.verifier V s t

theorem padded_iff (V : Machine) (x : Word) (w v : ℕ)
    (total : ∀ z : Word, z.length ≤ w → ∃ b, (V.run (V.initial x z) v).control = .halt b) :
    HistoryCNF.BinarySAT (Logical.file V.device (HistoryCNF.siteIndex V) x w
      (2*(v+x.length+w+1)+1) (2*v+x.length+w+3)) ↔
      ∃ z : Word, z.length ≤ w ∧ (V.run (V.initial x z) v).control = .halt true := by
  let u := v+x.length+w+1
  have more : v ≤ u := by dsimp [u]; omega
  have room : 2*u+1 = x.length+w+(2*v+x.length+w+3) := by dsimp [u]; omega
  have later (z : Word) (hz : z.length ≤ w) : ∃ b, (V.run (V.initial x z) u).control = .halt b := by
    obtain ⟨b,h⟩ := total z hz
    exact ⟨b,V.halt_persists _ more h⟩
  rw [Logical.sat_iff V.device (HistoryCNF.siteIndex V) x w _ _ room,two_mul]
  change (∃ a, (HistoryCNF.verifierCNF V x w u).eval a = true) ↔ _
  rw [HistoryCNF.verifierCNF_sat_iff V x w u later]
  constructor
  · rintro ⟨z,hz,yes⟩
    obtain ⟨b,early⟩ := total z hz
    exact ⟨z,hz,(V.halt_unique _ early yes) ▸ early⟩
  · rintro ⟨z,hz,yes⟩
    exact ⟨z,hz,V.halt_persists _ more yes⟩

theorem many_one {L : Language} (hL : InNP L) :
    ∃ f : Word → Word, MachineReduction.Writes f ∧
      ∀ x, L x = HistoryCNF.binarySATLanguage (f x) := by
  obtain ⟨V,s,t,total,accept⟩ := hL
  refine ⟨output V s t,writes V s t,fun x => Bool.eq_iff_iff.mpr ?_⟩
  rw [HistoryCNF.binarySATLanguage_correct]
  exact (accept x).trans (padded_iff V x (s.eval x.length) (t.eval x.length) (total x)).symm

/-- A decider for the raw language, on all valid and malformed words, pulls
back along the machine that writes the reduction output on a fresh tape. -/
theorem of_raw_sat {L : Language} (hL : InNP L) (sat : InP HistoryCNF.binarySATLanguage) : InP L := by
  obtain ⟨f,written,same⟩ := many_one hL
  have eq : L = HistoryCNF.binarySATLanguage ∘ f := funext same
  rw [eq]
  exact MachineReduction.pullback f written sat

theorem raw_sat_iff : InP HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  ⟨fun sat _ => ⟨p_subset_np,fun h => of_raw_sat h sat⟩,
   fun eq => (eq _).mpr BinarySATMembership.inNP⟩

end PhysicalPnp.HistoryWriter.Reduction
