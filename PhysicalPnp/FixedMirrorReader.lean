import PhysicalPnp.FixedMirrorPacket
import PhysicalPnp.FixedMirrorSignals
import PhysicalPnp.FixedSearchCrossingParallelSAT

/-! An autonomous fixed finite-state line compares the two ordinary names.
Only the raw bits, delimiter and origin marker are loaded. Opposite beacons
create the sole comparison packet, which samples the reflected bits on its
way back to the physical origin. -/
namespace PhysicalPnp.FixedMirror

structure Cell where
  light : FixedMirrorSignals.Cell
  origin : Bool
  one : Bool
  two : Bool
  pulse : Pulse
  deriving DecidableEq, Fintype

def difference (c : Cell) := (!c.two) && (c.light.bit != c.light.reflected)

def rule (l m r : Cell) : Cell :=
  ⟨FixedMirrorSignals.rule l.light m.light r.light,m.origin,l.origin,l.one,
    receive (FixedMirrorSignals.fire m.light r.light) m.pulse r.pulse (difference r)⟩

def device : LocalDevice where
  State := Cell
  load o m := ⟨FixedMirrorSignals.load o m,o,false,false,.empty⟩
  tick := rule
  read c := report c.pulse (difference c)
  quiescent := rfl

def row (x : Word) (t : ℕ) := evolve rule (device.start x) t

theorem lights (x : Word) (t : ℕ) (i : ℤ) : (row x t i).light = FixedMirrorSignals.signals x t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change FixedMirrorSignals.rule (row x t (i-1)).light (row x t i).light
      (row x t (i+1)).light = _
    rw [ih,ih,ih]
    rfl

private theorem origin (x : Word) (t : ℕ) (i : ℤ) : (row x t i).origin = decide (i=0) := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

private theorem second (x : Word) (t : ℕ) (positive : 2≤t) (i : ℤ) :
    (row x t i).two = decide (i=2) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le positive
  rw [Nat.add_comm]
  change (row x u (i-1-1)).origin = _
  rw [origin]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

def signalsDiffer (x : Word) (t : ℕ) (i : ℤ) := difference (row x t i)
def packet (x : Word) (t : ℕ) (i : ℤ) := (row x t i).pulse

theorem trajectory (x : Word) (m : ℕ) (size : x.length=2*m+1) :
    Run m (signalsDiffer x) (packet x) := by
  refine ⟨fun _=>rfl,fun t i=>?_⟩
  have trigger : FixedMirrorSignals.fire (FixedMirrorSignals.signals x t i) (FixedMirrorSignals.signals x t (i+1))
      = decide (t=m ∧ i=(m:ℤ)) := Bool.eq_iff_iff.mpr (by simpa using FixedMirrorSignals.fire_iff x m size t i)
  change receive (FixedMirrorSignals.fire (row x t i).light (row x t (i+1)).light) _ _ _ = _
  rw [lights,lights,trigger]
  rfl

def mismatch (x : Word) (m j : ℕ) := decide (j≠2) && (x[j]?.getD false != x[m+j]?.getD false)

theorem sample_difference (x : Word) (m : ℕ) (size : x.length=2*m+1) (j : ℕ) (h : j<m) :
    signalsDiffer x (3*m+3-2*j) j = mismatch x m j := by
  obtain ⟨head,reflected⟩ := FixedMirrorSignals.reflected_pair x m size j h
  simp only [signalsDiffer,difference,mismatch,lights,second x _ (by omega : 2≤3*m+3-2*j),
    head,reflected,List.getElem?_eq_getElem (by omega : j<x.length),
    List.getElem?_eq_getElem (by omega : m+j<x.length),Option.getD_some]
  have index : (j:ℤ)=2 ↔ j=2 := by omega
  by_cases eq : j=2 <;> simp [index,eq]

theorem compare (x : Word) (m : ℕ) (size : x.length=2*m+1) (pos : 0<m) :
    device.output x (3*m+3) = true ↔ ∃ j, j<m ∧ j≠2 ∧ x[j]?.getD false ≠ x[m+j]?.getD false := by
  have ok := (trajectory x m size).verdict pos (mismatch x m) (sample_difference x m size)
  simpa only [mismatch,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] using ok

theorem canonical (a b : FixedSearch.Crossing.Files.Payload n) :
    device.output (FixedSearch.Crossing.Files.file a b) (3*FixedSearch.Crossing.Parallel.width n + 3) =
      HistoryCNF.binarySATLanguage (FixedSearch.Crossing.Files.file a b) := by
  apply Bool.eq_iff_iff.mpr
  rw [compare _ _ (by rw [FixedSearch.Crossing.Files.file_length]; unfold FixedSearch.Crossing.Parallel.width; omega)
    (by unfold FixedSearch.Crossing.Parallel.width; omega),FixedSearch.Crossing.Parallel.raw_sat_iff]

end PhysicalPnp.FixedMirror
