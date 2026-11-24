import PhysicalPnp.Locality
import PhysicalPnp.UnaryClock

/-! A fixed radius-one signal rule on ordinary marked binary input.
The origin and delimiter launch opposite single pulses. Right-moving input
bits reflect once at the stationary delimiter. Times are measured from the
raw load at tick zero, with one tick for the direction change at the wall. -/
namespace PhysicalPnp.FixedMirrorSignals

open private layout_delimiter from PhysicalPnp.UnaryClock

structure Cell where
  bit : Bool
  wall : Bool
  rightBit : Bool
  reflected : Bool
  rightBeacon : Bool
  leftBeacon : Bool
  deriving DecidableEq, Fintype

/-- Outside the word, the data channel carries false. -/
def raw (x : Word) (i : ℤ) := decide (layout x [] i = .bit true)

def load (origin : Bool) (mark : Mark) : Cell :=
  let b := decide (mark = .bit true)
  let w := decide (mark = .delimiter)
  ⟨b,w,b,false,origin,w⟩

def rule (l c r : Cell) : Cell :=
  ⟨c.bit, c.wall, l.rightBit, if c.wall then c.rightBit else r.reflected,
    l.rightBeacon, r.leftBeacon⟩

def fire (c r : Cell) := c.rightBeacon && r.leftBeacon

def device : LocalDevice where
  State := Cell
  load := load
  tick := rule
  read := Cell.reflected
  quiescent := rfl

def signals (x : Word) : ℕ → ℤ → Cell := evolve rule (device.start x)

theorem states : Fintype.card Cell = 64 := by decide

theorem step (x : Word) (t : ℕ) (i : ℤ) :
    signals x (t+1) i = rule (signals x t (i-1)) (signals x t i) (signals x t (i+1)) := rfl

theorem stationary_bit (x : Word) (t : ℕ) (i : ℤ) : (signals x t i).bit = raw x i := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

theorem stationary_wall (x : Word) (t : ℕ) (i : ℤ) :
    (signals x t i).wall = decide (i = (x.length : ℤ)) := by
  induction t with
  | zero =>
    change decide (layout x [] i=.delimiter) = _
    simp only [layout_delimiter]
  | succ _ ih => exact ih

theorem raw_at (x : Word) (i : ℕ) (inside : i < x.length) : raw x (i : ℤ) = x[i] := by
  have mark : layout x [] (i : ℤ) = .bit x[i] := by
    simp [layout,List.getElem?_append_left (show i<(x.map Mark.bit).length by simpa),List.getElem?_eq_getElem,inside]
  simp [raw,mark]

theorem right_bit (x : Word) (t : ℕ) (i : ℤ) :
    (signals x t i).rightBit = raw x (i-(t:ℤ)) := by
  induction t generalizing i with
  | zero => simp [signals,evolve,device,LocalDevice.start,load,raw]
  | succ t ih =>
    change (signals x t (i-1)).rightBit = _
    rw [ih,show i-1-(t:ℤ) = i-((t+1:ℕ):ℤ) by omega]

theorem right_beacon (x : Word) (t : ℕ) (i : ℤ) :
    (signals x t i).rightBeacon = decide (i = (t:ℤ)) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change (signals x t (i-1)).rightBeacon = _
    rw [ih]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem left_beacon (x : Word) (t : ℕ) (i : ℤ) :
    (signals x t i).leftBeacon = decide (i+(t:ℤ) = (x.length:ℤ)) := by
  induction t generalizing i with
  | zero =>
    change decide (layout x [] i=.delimiter) = decide (i+0=(x.length:ℤ))
    simp only [layout_delimiter,add_zero]
  | succ t ih =>
    change (signals x t (i+1)).leftBeacon = _
    rw [ih]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem fire_coordinates (x : Word) (t : ℕ) (i : ℤ) :
    fire (signals x t i) (signals x t (i+1)) = true ↔ i=(t:ℤ) ∧ x.length=2*t+1 := by
  simp only [fire,right_beacon,left_beacon,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- A comparison launches at a single spacetime point for every odd raw
length. The controller receives only the two local beacon bits. -/
theorem fire_iff (x : Word) (m : ℕ) (size : x.length = 2*m+1) (t : ℕ) (i : ℤ) :
    fire (signals x t i) (signals x t (i+1)) = true ↔ t=m ∧ i=(m:ℤ) := by
  rw [fire_coordinates,size]
  omega

theorem reflected_step (x : Word) (t : ℕ) (i : ℤ) :
    (signals x (t+1) i).reflected = if i=(x.length:ℤ) then (signals x t i).rightBit
      else (signals x t (i+1)).reflected := by
  change (if (signals x t i).wall then _ else _) = _
  simp only [stationary_wall,decide_eq_true_eq]
  rfl

/-- After the return front reaches i, its data address is determined by the
two unit-speed trips and the single local reflection tick. -/
theorem reflected_after_wall (x : Word) (t : ℕ) (i : ℤ) (left : i ≤ (x.length:ℤ))
    (arrived : (x.length:ℤ)-i < (t:ℤ)) :
    (signals x t i).reflected = raw x (2*(x.length:ℤ)-i+1-(t:ℤ)) := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [reflected_step]
    by_cases atWall : i=(x.length:ℤ)
    · rw [if_pos atWall,right_bit]
      congr 1
      omega
    · rw [if_neg atWall,ih (i+1) (by omega) (by omega)]
      congr 1
      omega

/-- The two input bits a half-block apart are present at the same cell.
The construction works for arbitrary data on the ordinary unannotated tape. -/
theorem reflected_pair (x : Word) (m : ℕ) (size : x.length=2*m+1) (j : ℕ) (hj : j<m) :
    (signals x (3*m+3-2*j) j).bit = x[j]'(by omega) ∧
    (signals x (3*m+3-2*j) j).reflected = x[m+j]'(by omega) := by
  constructor
  · rw [stationary_bit,raw_at x j (by omega)]
  · rw [reflected_after_wall x _ _ (by omega) (by omega)]
    rw [show 2*(x.length:ℤ)-(j:ℤ)+1-((3*m+3-2*j:ℕ):ℤ) = ((m+j:ℕ):ℤ) by omega]
    exact raw_at x (m+j) (by omega)

theorem reflected_getD (x : Word) (m : ℕ) (size : x.length=2*m+1) (j : ℕ) (hj : j<m) :
    (signals x (3*m+3-2*j) j).bit = x[j]?.getD false ∧
    (signals x (3*m+3-2*j) j).reflected = x[m+j]?.getD false := by
  simpa only [List.getElem?_eq_getElem (show j<x.length by omega),
    List.getElem?_eq_getElem (show m+j<x.length by omega),Option.getD_some]
    using reflected_pair x m size j hj

end PhysicalPnp.FixedMirrorSignals
