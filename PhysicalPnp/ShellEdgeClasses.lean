import PhysicalPnp.ShellEdgeSerial
import PhysicalPnp.HistoryWriterReduction

/-! Decision and verification on the padded cubical edge, with either the
prescribed initial marks or the charged single-port preparation. The public
side length and deadlines depend only on the original input length. -/
namespace PhysicalPnp.ShellEdgeSimulation

def Decision (d : ℕ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (p : Polynomial ℕ),∀ x,
    report D d ((extent 0 p).eval x.length) x [] ((ticks p).eval x.length)=L x

def VerificationClass (d : ℕ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (s p : Polynomial ℕ),∀ x,L x=true ↔ ∃w : Word,
    w.length≤s.eval x.length ∧ report D d ((extent s p).eval x.length) x w ((ticks p).eval x.length)=true

theorem room (s p : Polynomial ℕ) (n : ℕ) : (ticks p).eval n<(extent s p).eval n+2 := by
  simp [extent]
  omega

theorem decision_iff (d : ℕ) (L : Language) : Decision d L ↔ InP L := by
  constructor
  · rintro ⟨D,p,works⟩
    apply inLocalP_iff_inP.mp
    refine ⟨D,ticks p,fun x=>?_⟩
    exact (report_eq D d _ x [] _ (room 0 p x.length)).symm.trans (works x)
  · intro source
    obtain ⟨M,p,works⟩:=p_forward d L source
    exact ⟨M.device,p,works⟩

theorem verification_iff (d : ℕ) (L : Language) : VerificationClass d L ↔ InNP L := by
  constructor
  · rintro ⟨D,s,p,works⟩
    apply inLocalNP_iff_inNP.mp
    refine ⟨D,s,ticks p,fun x=>?_⟩
    simpa only [report_eq D d _ _ _ _ (room s p x.length)] using works x
  · intro source
    obtain ⟨M,s,p,works⟩:=np_forward d L source
    exact ⟨M.device,s,p,works⟩

namespace Serial

/-- A source supplies the framed marks at the corner. One synchronized
onsite installation after the public loading deadline selects the ordinary
update rule. The readout deadline includes this one round. -/
def Decision (d : ℕ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (p : Polynomial ℕ),∀ x,
    report D d ((extent 0 p).eval x.length) x [] ((preload 0).eval x.length)
      ((ticks p).eval x.length)=L x

def VerificationClass (d : ℕ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (s p : Polynomial ℕ),∀x,L x=true ↔ ∃w : Word,w.length≤s.eval x.length ∧
    report D d ((extent s p).eval x.length) x w ((preload s).eval x.length) ((ticks p).eval x.length)=true

theorem decision_iff (d : ℕ) (L : Language) : Decision d L ↔ InP L := by
  constructor
  · rintro ⟨D,p,works⟩
    apply (ShellEdgeSimulation.decision_iff d L).mp
    refine ⟨D,p,fun x=>?_⟩
    exact (report_eq D d _ x [] _ _ (preload_ready 0 x [] (by simp))).symm.trans (works x)
  · intro source
    obtain ⟨M,p,works⟩:=p_forward d L source
    exact ⟨M.device,p,works⟩

theorem verification_iff (d : ℕ) (L : Language) : VerificationClass d L ↔ InNP L := by
  constructor
  · rintro ⟨D,s,p,works⟩
    apply (ShellEdgeSimulation.verification_iff d L).mp
    refine ⟨D,s,p,fun x=>(works x).trans (exists_congr (fun w=>and_congr_right (fun short=>?_)))⟩
    rw [report_eq D d _ x w _ _ (preload_ready s x w short)]
  · intro source
    obtain ⟨M,s,p,works⟩:=np_forward d L source
    exact ⟨M.device,s,p,works⟩

theorem sat_transfer (d : ℕ) : Decision d HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (decision_iff d _).trans HistoryWriter.Reduction.raw_sat_iff

end Serial

theorem sat_transfer (d : ℕ) : Decision d HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (decision_iff d _).trans HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ShellEdgeSimulation
