import PhysicalPnp.ShellMeasuredCompiler
import PhysicalPnp.ShellCornerClasses
import PhysicalPnp.UnaryClock

/-! Two input-dependent hardware selectors have ordinary polynomial clocks.
For verification both selectors see the same single candidate witness as
the local device. The observed physical time includes the serial start wave. -/
namespace PhysicalPnp.ShellSerial.Measured

open ShellMeasuredInput ShellFullPort.Corner

def Selector (f : Word → Word → ℕ) : Prop :=
  ∃ (C : Machine) (p : Polynomial ℕ), ∀ x w, Measures C x w (p.eval x.length) (f x w)

theorem from_length (p : Polynomial ℕ) : Selector (fun x _ => p.eval x.length) :=
  UnaryClock.polynomial_pair_deadline p

noncomputable def observe (D : Device (d+2) A) (s : Polynomial ℕ) (size time : Word → Word → ℕ) (x w : Word) :=
  let loading := (ShellEdgeSimulation.Serial.preload s).eval x.length
  let row := physical D (size x w) (commands x w loading) (loading+1+3*time x w)
  (ShellFullPort.Wave.visible (row (origin (d+1) (size x w))).2).any D.read

theorem observe_eq (D : Device (d+2) A) (s : Polynomial ℕ) (size time : Word → Word → ℕ) (x w : Word)
    (short : w.length ≤ s.eval x.length) :
    observe D s size time x w = answer D (size x w) (time x w) x w :=
  readout D _ x w _ _ (ShellEdgeSimulation.Serial.preload_ready s x w short)

def Decision (d : ℕ) (L : Language) :=
  ∃ (k : ℕ) (D : Device (d+2) (Fin k)) (size time : Word → Word → ℕ),
    Selector size ∧ Selector time ∧ ∀ x, observe D 0 size time x [] = L x

def VerificationClass (d : ℕ) (L : Language) :=
  ∃ (k : ℕ) (D : Device (d+2) (Fin k)) (s : Polynomial ℕ) (size time : Word → Word → ℕ),
    Selector size ∧ Selector time ∧ ∀ x, L x=true ↔
      ∃ w : Word, w.length ≤ s.eval x.length ∧ observe D s size time x w=true

theorem decision_iff (d : ℕ) (L : Language) : Decision d L ↔ InP L := by
  constructor
  · rintro ⟨_,D,size,time,⟨C,pc,c⟩,⟨T,pt,t⟩,spec⟩
    obtain ⟨M,p,ran⟩ := compile D C T pc pt
    refine ⟨M,p,fun x => ?_⟩
    rw [ran _ _ _ _ (c x []) (t x []),←observe_eq D 0 size time x [] (by simp),spec]
  · intro mem
    obtain ⟨k,D,size,time,spec⟩ := p_to_shell d L mem
    exact ⟨k,D,_,_,from_length size,from_length time,fun x =>
      (observe_eq D 0 _ _ x [] (by simp)).trans (spec x)⟩

theorem verification_iff (d : ℕ) (L : Language) : VerificationClass d L ↔ InNP L := by
  constructor
  · rintro ⟨_,D,s,size,time,⟨C,pc,c⟩,⟨T,pt,t⟩,spec⟩
    obtain ⟨M,p,ran⟩ := compile D C T pc pt
    refine ⟨M,s,p,fun x w _ => ⟨_,ran x w _ _ (c x w) (t x w)⟩,fun x => (spec x).trans ?_⟩
    apply exists_congr
    intro w
    apply and_congr_right
    intro short
    rw [observe_eq D _ _ _ _ _ short,ran _ _ _ _ (c x w) (t x w)]
    exact ⟨congrArg Control.halt,Control.halt.inj⟩
  · intro mem
    obtain ⟨k,D,s,size,time,spec⟩ := np_to_shell d L mem
    refine ⟨k,D,s,_,_,from_length size,from_length time,fun x => (spec x).trans ?_⟩
    apply exists_congr
    intro w
    apply and_congr_right
    intro short
    rw [observe_eq D _ _ _ _ _ short]

theorem sat_iff (d : ℕ) : Decision d HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (decision_iff d _).trans HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ShellSerial.Measured
