import PhysicalPnp.BinarySATMembership
import PhysicalPnp.MachineReduction

/-! The precise native construction sufficient for the binary SAT converse.
Existing tableau formulas give the correct words and polynomial output length.
A tape writer for these words would put their computation under the same clock. -/
namespace PhysicalPnp.BinarySATReduction

def historyWord (V : Machine) (e : V.device.State ≃ Fin k) (s t : Polynomial ℕ) (x : Word) :=
  HistoryCNF.serialize (HistoryCNF.encode V.device e x (s.eval x.length) (t.eval x.length))

def WritesHistories : Prop := ∀ (V : Machine) (k : ℕ) (e : V.device.State ≃ Fin k) (s t : Polynomial ℕ),
  MachineReduction.Writes (historyWord V e s t)

/-- This implication applies separately to a selected verifier, state
numbering and clock pair. Its premise supplies an actual bounded tape writer. -/
theorem via_writer {L : Language} (V : Machine) (e : V.device.State ≃ Fin k) (s t : Polynomial ℕ)
    (language : ∀ x,L x=HistoryCNF.binarySATLanguage (historyWord V e s t x))
    (writer : MachineReduction.Writes (historyWord V e s t)) (sat : InP HistoryCNF.binarySATLanguage) : InP L := by
  have eq : L=HistoryCNF.binarySATLanguage ∘ historyWord V e s t := funext language
  rw [eq]
  exact MachineReduction.pullback _ writer sat

theorem iff_of_history_writers (writers : WritesHistories) : PEqualsNP ↔ InP HistoryCNF.binarySATLanguage := by
  constructor
  · exact fun h => (h _).mpr BinarySATMembership.inNP
  · intro sat L
    refine ⟨p_subset_np,?_⟩
    intro hL
    obtain ⟨V,k,e,s,t,correct⟩ := HistoryCNF.np_has_binary_cnf hL
    exact via_writer V e s t (fun x => (correct x).1) (writers V k e s t) sat

end PhysicalPnp.BinarySATReduction
