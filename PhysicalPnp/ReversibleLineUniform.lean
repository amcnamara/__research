import PhysicalPnp.ReversibleLineQuantum
import PhysicalPnp.ConeLoaderComparison
import PhysicalPnp.BinarySATReduction

/-!
# A uniform measured-circuit characterization of P

A description contains one finite local device and one finite arithmetic
clock. The four-opcode emitter uses only the length and the value of that
clock. Its accepting probability is computed in the tensor-product circuit.
The native folded-tape simulation supplies the reverse complexity inclusion.
-/

namespace PhysicalPnp.ReversibleLine.Uniform

structure Description where
  device : LocalDevice
  compare : DecidableEq device.State
  counters : ℕ
  clock : ClockProgram.Script (Fin counters)

attribute [instance] Description.compare

def Description.instructions (C : Description) (n : ℕ) : List Instruction :=
  program n (evalClock n C.clock)

noncomputable def Description.apparatus (C : Description) : Quantum.Family :=
  Quantum.lift (family C.device (fun n => evalClock n C.clock))

theorem Description.resources (C : Description) : C.apparatus.Bounded := by
  obtain ⟨w,d,res⟩ := family_bounds C.device (fun n => evalClock n C.clock)
    C.clock.output (fun n => evalClock_eq n C.clock)
  refine ⟨w,d,fun n => ⟨(res n).1,?_⟩⟩
  simpa only [Description.apparatus,Quantum.lift,Quantum.layers_depth] using (res n).2

theorem Description.depth (C : Description) (n : ℕ) :
    (C.apparatus.program n).length=(C.instructions n).length := by
  simp [Description.apparatus,Quantum.lift,Quantum.layers_depth,family,Description.instructions]

theorem Description.born_eq (C : Description) (x : Word) :
    C.apparatus.born x = if C.device.output x (evalClock x.length C.clock) then 1 else 0 := by
  rw [Description.apparatus,Quantum.lift_born,family_out]

/-- The verdict is the threshold of the actual output probability. On all
these inputs the final measurement has one certain outcome. -/
noncomputable def Description.verdict (C : Description) (x : Word) : Bool :=
  decide ((1/2 : ℝ) ≤ C.apparatus.born x)

theorem Description.verdict_eq (C : Description) (x : Word) :
    C.verdict x=C.device.output x (evalClock x.length C.clock) := by
  rw [Description.verdict,C.born_eq]
  cases C.device.output x (evalClock x.length C.clock) <;> norm_num

theorem Description.decides_iff (C : Description) (L : Language) :
    C.apparatus.Decides L ↔ ∀ x, C.verdict x=L x := by
  change (∀ x, if L x then 2/3 ≤ C.apparatus.born x else C.apparatus.born x≤1/3) ↔ _
  apply forall_congr'
  intro x
  rw [C.verdict_eq,C.born_eq]
  cases L x <;> cases C.device.output x (evalClock x.length C.clock) <;> norm_num

/-- The fixed gate generator, raw local loader, and single output port are
part of this class definition. There is one description for all file lengths. -/
def Recognizes (L : Language) : Prop := ∃ C : Description, C.apparatus.Decides L

theorem local_iff (L : Language) : InLocalP L ↔ Recognizes L := by
  constructor
  · rintro ⟨D,p,correct⟩
    classical
    obtain ⟨k,s,_,eq⟩ := ClockProgram.polynomial_script p
    let C : Description := ⟨D,Classical.decEq _,k,s⟩
    refine ⟨C,(C.decides_iff L).mpr (fun x => ?_)⟩
    rw [C.verdict_eq]
    change D.output x (evalClock x.length s)=L x
    rw [evalClock_eq,eq,correct]
  · rintro ⟨C,h⟩
    refine ⟨C.device,C.clock.output,fun x => ?_⟩
    simpa only [Description.verdict_eq,evalClock_eq] using (C.decides_iff L).mp h x

theorem inP_iff (L : Language) : InP L ↔ Recognizes L :=
  inLocalP_iff_inP.symm.trans (local_iff L)

theorem recognizes_iff_exact (L : Language) :
    Recognizes L ↔ ∃ C : Description, ∀ x, C.verdict x=L x :=
  exists_congr (fun C => C.decides_iff L)

theorem failure_iff (L : Language) :
    ¬Recognizes L ↔ ∀ C : Description, ∃ x : Word, C.verdict x≠L x := by
  classical
  rw [recognizes_iff_exact]
  push_neg
  rfl

theorem equality_iff : PEqualsNP ↔ ∀ L, InNP L → Recognizes L := by
  simpa only [←inP_iff] using (p_equals_np_iff_local_realization.trans (by simp [inLocalP_iff_inP]))

theorem separation (L : Language) (np : InNP L) (fails : ∀ C : Description,
    ∃ x : Word, C.verdict x≠L x) : ¬PEqualsNP :=
  fun h => (failure_iff L).mpr fails (equality_iff.mp h L np)

/-- Some ordinary NP language defeats every one of these uniformly generated
physical readers on at least one ordinary input, exactly when P and NP differ. -/
theorem separation_iff : ¬PEqualsNP ↔ ∃ L : Language, InNP L ∧
    ∀ (D : LocalDevice) (e : DecidableEq D.State) (k : ℕ) (s : ClockProgram.Script (Fin k)),
      ∃ x : Word, (Description.mk D e k s).verdict x≠L x := by
  classical
  constructor
  · intro fail
    rw [equality_iff] at fail
    push_neg at fail
    obtain ⟨L,np,h⟩ := fail
    exact ⟨L,np,fun D e k s => (failure_iff L).mp h ⟨D,e,k,s⟩⟩
  · rintro ⟨L,np,h⟩
    exact separation L np (fun ⟨D,e,k,s⟩ => h D e k s)

theorem raw_lower_separates (fails : ∀ C : Description, ∃ x : Word,
    C.verdict x≠HistoryCNF.binarySATLanguage x) : ¬PEqualsNP :=
  separation _ BinarySATMembership.inNP fails

/-- The converse restricted to this one SAT language needs the ordinary
polynomial-time history-writing reduction on the repository's machine. -/
theorem raw_iff_of_writers (writers : BinarySATReduction.WritesHistories) :
    ¬PEqualsNP ↔ ∀ C : Description, ∃ x : Word, C.verdict x≠HistoryCNF.binarySATLanguage x :=
  (not_congr ((BinarySATReduction.iff_of_history_writers writers).trans (inP_iff _))).trans (failure_iff _)

end PhysicalPnp.ReversibleLine.Uniform
