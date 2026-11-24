import PhysicalPnp.ShellFullCompiler
import PhysicalPnp.ShellFullPortTable

/-! The classification for the physical run with a single driven corner,
a fixed finite local table and a single observation. Its public clock
includes transmission of the word, delimiter, certificate and start pulse. -/

namespace PhysicalPnp.ShellFullPort.Corner

open ShellSerial

noncomputable def verdict (D : Device (d+2) A) (m : ℕ) (s time : Polynomial ℕ) (x w : Word) : Bool :=
  let loading := (ShellEdgeSimulation.Serial.preload s).eval x.length
  let t := time.eval x.length
  let row := physical D m (commands x w loading) (loading+1+3*t)
  (Wave.visible (row (origin (d+1) m)).2).any D.read

theorem verdict_eq (D : Device (d+2) A) (m : ℕ) (s time : Polynomial ℕ) (x w : Word)
    (short : w.length ≤ s.eval x.length) :
    verdict D m s time x w = answer D m (time.eval x.length) x w :=
  readout D m x w _ _ (ShellEdgeSimulation.Serial.preload_ready s x w short)

def Decision (d : ℕ) (L : Language) : Prop :=
  ∃ (k : ℕ) (D : Device (d+2) (Fin k)) (size time : Polynomial ℕ), ∀ x : Word,
    verdict D (size.eval x.length) 0 time x [] = L x

def VerificationClass (d : ℕ) (L : Language) : Prop :=
  ∃ (k : ℕ) (D : Device (d+2) (Fin k)) (s size time : Polynomial ℕ), ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length ≤ s.eval x.length ∧
      verdict D (size.eval x.length) s time x w = true

theorem decision_iff (d : ℕ) (L : Language) : Decision d L ↔ InP L := by
  rw [← shellP_iff d L]
  simp only [Decision, ShellP, verdict_eq _ _ _ _ _ [] (by simp)]

theorem verification_iff (d : ℕ) (L : Language) : VerificationClass d L ↔ InNP L := by
  rw [← shellNP_iff d L]
  have same (k : ℕ) (D : Device (d+2) (Fin k)) (s size time : Polynomial ℕ) (x w : Word) :
      (w.length ≤ s.eval x.length ∧ verdict D (size.eval x.length) s time x w=true) ↔
      (w.length ≤ s.eval x.length ∧ answer D (size.eval x.length) (time.eval x.length) x w=true) := by
    apply and_congr_right
    intro short
    rw [verdict_eq D _ s time x w short]
  simp only [VerificationClass, ShellNP, same]

theorem sat_iff (d : ℕ) : Decision d HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (decision_iff d _).trans HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ShellFullPort.Corner
