import PhysicalPnp.FixedMirrorReader
import PhysicalPnp.HistoryBoundaryQuarterCode
import PhysicalPnp.HistoryBoundaryCodedDevice
import Mathlib.Tactic.DeriveEncodable

/-! An error-corrected autonomous comparator for the canonical two-name SAT
files. The input mark and origin bit are encoded separately at each site.
Faults may be coordinated, including at the loader and the last detection
tick. The clock here counts exact applications of the radius-one refresh. -/
namespace PhysicalPnp.FixedMirror.Robust

open HistoryBoundaryCodeCapacity (Cells faceCost)
open HistoryBoundaryCodeNoise (Received Distance Universal directed)

deriving instance Encodable for FixedMirrorSignals.Cell, FixedMirror.Pulse, FixedMirror.Cell

private def fields : Cell ≃ FixedMirrorSignals.Cell × Bool × Bool × Bool × Pulse where
  toFun c := (c.light,c.origin,c.one,c.two,c.pulse)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cell_count : Fintype.card Cell = 4096 := by
  rw [Fintype.card_congr fields]
  have packets : Fintype.card Pulse=8 := by decide
  simp [FixedMirrorSignals.states,packets]

def index : Cell ≃ Fin 4096 := Encodable.fintypeEquivFin.trans (finCongr cell_count)

def bits : Cell ≃ HistoryBoundaryQuarterCode.Bits 12 := index.trans (HistoryBoundaryQuarterCode.wordIndex 12).symm

abbrev Store := Cells 16380

def code (c : Cell) : Store := HistoryBoundaryQuarterCode.code (bits c)

theorem weight (c : Cell) : (code c).card=8190 := HistoryBoundaryQuarterCode.code_weight _

theorem directed_eq {a b : Cell} (ne : a≠b) : directed (code a) (code b)=4096 :=
  HistoryBoundaryQuarterCode.directed_eq _ _ (fun same=>ne (bits.injective same))

theorem distance {e s : ℕ} (budget : e+s≤4095) : Distance code e s := by
  intro a b ne
  rw [directed_eq ne]
  omega

private instance : DecidableEq FixedMirror.device.State := inferInstanceAs (DecidableEq Cell)

/-- A fixed increasing gate and upward readout for each chosen loss budget.
The physical input loader is a local encoding of the ordinary marked tape. -/
def device (e s : ℕ) (budget : e+s≤4095) : LocalDevice :=
  HistoryBoundaryCodedDevice.device FixedMirror.device code (distance budget)

theorem loader (e s : ℕ) (budget : e+s≤4095) (origin : Bool) (mark : Mark) :
    (device e s budget).load origin mark = code (FixedMirror.device.load origin mark) := rfl

def order (e s : ℕ) (budget : e+s≤4095) :
    HistoryBoundaryOrderedLift.BitOrder (device e s budget) :=
  HistoryBoundaryCodedDevice.bitOrder FixedMirror.device code (distance budget)

theorem ports (e s : ℕ) (budget : e+s≤4095) :
    @Fintype.card (order e s budget).Port (order e s budget).finite = 16380 :=
  Fintype.card_fin _

/-- All port subsets at every mutable axis site are included in the regional
area test, even those outside any valid receipt. -/
theorem area_iff (e s : ℕ) (budget : e+s≤4095) {planck face : ℝ} (hp : 0<planck) :
    AreaSimulation.Budget (@Fintype.card (device e s budget).State (device e s budget).finiteState)
      planck face ↔ planck*(16380*Real.log 2)≤face := by
  simpa only [faceCost,Nat.cast_ofNat] using
    HistoryBoundaryCodedDevice.budget_iff FixedMirror.device code (distance budget) hp (face:=face)

/-- Necessary width for a code serving every increasing readout and refresh
of this full declared alphabet, at a quarter of its own port width. -/
theorem least_universal {b e s : ℕ} (enc : Cell→Cells b) (allRules : Universal enc e s)
    (quarter : b≤4*(e+s)) : 16380≤b := by
  have upper := HistoryBoundaryCodeFraction.quarter_width enc
    ((HistoryBoundaryCodeNoise.universal_iff enc e s).mp allRules) quarter
  rw [cell_count] at upper
  omega

/-- The origin's backwards causal cone when read at T. -/
def inCone (T t : ℕ) (i : ℤ) := (t:ℤ)-T ≤ i ∧ i ≤ (T:ℤ)-t

/-- Only the finite set of sites and ticks that can reach this readout is
constrained. Each error is measured against the actual refreshed value. -/
structure ConeTrace (allowed : Store→Store→Prop) (tick : Rule Store) (x : Word) (T : ℕ)
    (obs : ℕ→ℤ→Store) : Prop where
  initial : ∀i,inCone T 0 i → allowed (code (FixedMirror.device.start x i)) (obs 0 i)
  refresh : ∀t i,inCone T (t+1) i → allowed (tickLine tick (obs t) i) (obs (t+1) i)

theorem tracks (allowed : Store→Store→Prop) (tick : Rule Store)
    (restore : ∀ (l m r : Cell) (u v w : Store), allowed (code l) u → allowed (code m) v →
      allowed (code r) w → tick u v w = code (FixedMirror.rule l m r))
    (x : Word) (T : ℕ) (obs : ℕ→ℤ→Store) (run : ConeTrace allowed tick x T obs)
    (t : ℕ) (i : ℤ) (inside : inCone T t i) :
    allowed (code (FixedMirror.row x t i)) (obs t i) := by
  induction t generalizing i with
  | zero => exact run.initial i inside
  | succ t ih =>
    obtain ⟨lo,hi⟩ := inside
    have previous (j : ℤ) (lower : i-1 ≤ j) (upper : j ≤ i+1) :
        allowed (code (FixedMirror.row x t j)) (obs t j) := ih j ⟨by omega,by omega⟩
    have clean := restore _ _ _ _ _ _ (previous (i-1) (by omega) (by omega))
      (previous i (by omega) (by omega)) (previous (i+1) (by omega) (by omega))
    have now := run.refresh t i ⟨lo,hi⟩
    change allowed (tick (obs t (i-1)) (obs t i) (obs t (i+1))) _ at now
    rw [clean] at now
    exact now

/-- This fixed time is a property of the autonomous packet, measured from
the raw load. It is independent of both input names. -/
def deadline (n : ℕ) := 3*FixedSearch.Crossing.Parallel.width n+3

theorem deadline_eq (n : ℕ) : deadline n=12*n+18 := by
  simp only [deadline,FixedSearch.Crossing.Parallel.width]
  omega

set_option maxRecDepth 4096 in
theorem raw_verdict (e s : ℕ) (budget : e+s≤4095) (x : Word)
    (T : ℕ) (obs : ℕ→ℤ→Store) (run : ConeTrace (Received e s) (device e s budget).tick x T obs) :
    (device e s budget).read (obs T 0) = FixedMirror.device.output x T := by
  have atOrigin := tracks _ _ (HistoryBoundaryCodeNoise.transition_received code (distance budget) FixedMirror.rule)
    x T obs run T 0 (by simp [inCone])
  letI : Fintype FixedMirror.device.State := FixedMirror.device.finiteState
  dsimp only [device,HistoryBoundaryCodedDevice.device,LocalDevice.output]
  exact HistoryBoundaryCodeNoise.read_received (S:=FixedMirror.device.State) code
    (distance budget) FixedMirror.device.read _ _ atOrigin

/-- For every pair of actual input names, the perturbed physical readout
returns the ordinary raw SAT verdict at its original detection tick. -/
theorem canonical (e s : ℕ) (budget : e+s≤4095) (a b : FixedSearch.Crossing.Files.Payload n)
    (obs : ℕ→ℤ→Store) (run : ConeTrace (Received e s) (device e s budget).tick
      (FixedSearch.Crossing.Files.file a b) (deadline n) obs) :
    (device e s budget).read (obs (deadline n) 0) =
      HistoryCNF.binarySATLanguage (FixedSearch.Crossing.Files.file a b) :=
  (raw_verdict e s budget _ _ obs run).trans (FixedMirror.canonical a b)

end PhysicalPnp.FixedMirror.Robust
