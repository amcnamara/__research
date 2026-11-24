import PhysicalPnp.VerifierMaskMatchedFlagsBounds
import PhysicalPnp.FixedSearchCrossingFiles
import Mathlib.Tactic

/-! Exact calibration of independent retained flags from the matched 165-bit
pair. Binary powering multiplies fixed-point intervals and rounds outwards.
Only the endpoints, which are scaled by 2^100, enter the integer certificate. -/
namespace PhysicalPnp.VerifierMaskMatchedFlags

namespace FixedPoint

structure Interval where
  lower : ℕ
  upper : ℕ
  deriving DecidableEq, Repr

/-- Scaled real enclosures, also certifying nonnegativity. -/
def Contains (D : ℕ) (a : Interval) (x : ℝ) : Prop :=
  (a.lower:ℝ)≤D*x ∧ D*x≤(a.upper:ℝ)

/-- The successor of the quotient rounds outward, also for exact products. -/
def mul (D : ℕ) (a b : Interval) : Interval :=
  ⟨a.lower*b.lower/D,a.upper*b.upper/D+1⟩

theorem mul_contains {D : ℕ} (positive : 0<D) {a b : Interval} {x y : ℝ}
    (ha : Contains D a x) (hb : Contains D b y) : Contains D (mul D a b) (x*y) := by
  have pos : 0<(D:ℝ) := by exact_mod_cast positive
  have low : ((a.lower*b.lower/D : ℕ):ℝ)*D≤(a.lower:ℝ)*b.lower := by
    exact_mod_cast Nat.div_mul_le_self (a.lower*b.lower) D
  have high : (a.upper:ℝ)*b.upper≤((a.upper*b.upper/D+1 : ℕ):ℝ)*D := by
    exact_mod_cast (Nat.lt_mul_div_succ (a.upper*b.upper) positive).le.trans_eq (Nat.mul_comm _ _)
  constructor
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    calc
      _≤(a.lower:ℝ)*b.lower := low
      _≤((D:ℝ)*x)*(D*y) := mul_le_mul ha.1 hb.1 (by positivity) ((Nat.cast_nonneg _).trans ha.1)
      _=_ := by ring
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    calc
      _=((D:ℝ)*x)*(D*y) := by ring
      _≤(a.upper:ℝ)*b.upper := mul_le_mul ha.2 hb.2 ((Nat.cast_nonneg _).trans hb.1) (Nat.cast_nonneg _)
      _≤_ := high

def advance (D : ℕ) (a u : Interval) (b : Bool) : Interval :=
  let sq:=mul D u u
  if b then mul D sq a else sq

/-- Read a little-endian binary exponent. Each digit squares once and
multiplies by the fixed base only when that digit is set. -/
def powerBits (D : ℕ) (a : Interval) : List Bool→Interval
  | []=>⟨D,D⟩
  | b::bs=>advance D a (powerBits D a bs) b

private theorem bits_contains {D : ℕ} (positive : 0<D) {a : Interval} {x : ℝ}
    (start : Contains D a x) (bs : List Bool) :
    Contains D (powerBits D a bs) (x^(bs.foldr Nat.bit 0)) := by
  induction bs with
  | nil=>simp [powerBits,Contains]
  | cons b bs ih=>
    have sq:=mul_contains positive ih ih
    cases b with
    | false=>simpa [powerBits,advance,Nat.bit,two_mul,pow_add] using sq
    | true=>simpa [powerBits,advance,Nat.bit,two_mul,pow_add] using mul_contains positive sq start

open private numeral from PhysicalPnp.FixedSearchLast

def power (D : ℕ) (a : Interval) (q : ℕ) := powerBits D a q.bits

theorem power_contains {D : ℕ} (positive : 0<D) {a : Interval} {x : ℝ}
    (start : Contains D a x) (q : ℕ) : Contains D (power D a q) (x^q) := by
  simpa only [power,numeral] using bits_contains positive start q.bits

abbrev Line := Bool × Interval

def endpoint (D : ℕ) : List Line → Interval
  | []=>⟨D,D⟩ | (_,v)::_=>v

/-- An independent checker of a supplied list of intermediate enclosures.
Each multiplication takes explicit bounded integers from neighboring lines. -/
def checks (D : ℕ) (a : Interval) : List Line → Bool
  | []=>true
  | (b,v)::rs=>decide (v=advance D a (endpoint D rs) b) && checks D a rs

theorem checked (D : ℕ) (a : Interval) (rs : List Line) (valid : checks D a rs=true) :
    powerBits D a (rs.map Prod.fst)=endpoint D rs := by
  induction rs with
  | nil=>rfl
  | cons line rs ih=>
    rcases line with ⟨b,v⟩
    obtain ⟨written,tail⟩:=Bool.and_eq_true_iff.mp valid
    change advance D a (powerBits D a (rs.map Prod.fst)) b=v
    rw [ih tail]
    exact (of_decide_eq_true written).symm

end FixedPoint

private def scale : ℕ := 2^100
private def base : FixedPoint.Interval :=
  let k:=(2^46-177147)*2^54
  ⟨k,k⟩

private theorem exactly : FixedPoint.Contains scale base (1-(177147:ℝ)/2^46) := by
  norm_num [FixedPoint.Contains,scale,base]

/-- Shared high digits of both exponents. In little-endian order each row
uses the endpoint in the following row. The implicit final row is exactly one. -/
private def common : List FixedPoint.Line := [
    (false,⟨1162440727153232862923140332471,1162440727153232862923187280231⟩),
    (true,⟨1213906374275024178257660711678,1213906374275024178257685224835⟩),
    (true,⟨1240487463799784660265645837556,1240487463799784660265658362518⟩),
    (false,⟨1253995487240695961555300104591,1253995487240695961555306435265⟩),
    (false,⟨1260804557448996223930235311574,1260804557448996223930238494098⟩),
    (false,⟨1264222944745390706047093386510,1264222944745390706047094982086⟩),
    (false,⟨1265935612394561803999942593371,1265935612394561803999943392239⟩),
    (false,⟨1266792816091983304521408808180,1266792816091983304521409207884⟩),
    (false,⟨1267221635580694959515245537661,1267221635580694959515245737580⟩),
    (false,⟨1267436099756538633087482131791,1267436099756538633087482231767⟩),
    (true,⟨1267543345455019236218795619548,1267543345455019236218795669540⟩),
    (true,⟨1267596973302765960156286704205,1267596973302765960156286729201⟩),
    (false,⟨1267623788077475839399601327984,1267623788077475839399601340481⟩),
    (true,⟨1267637194081963702924291232871,1267637194081963702924291239119⟩),
    (false,⟨1267643898732964121294698023170,1267643898732964121294698026293⟩),
    (false,⟨1267647249476168277958268319916,1267647249476168277958268321477⟩),
    (true,⟨1267648924851091717404911551529,1267648924851091717404911552309⟩),
    (false,⟨1267649764134981053676188040742,1267649764134981053676188041131⟩),
    (true,⟨1267650182181536295722418891690,1267650182181536295722418891884⟩),
    (true,⟨1267650392800463681934114155443,1267650392800463681934114155539⟩),
    (false,⟨1267650498109940497843467179250,1267650498109940497843467179297⟩),
    (false,⟨1267650549169083921375562754190,1267650549169083921375562754213⟩),
    (false,⟨1267650574698656404362497192974,1267650574698656404362497192985⟩),
    (false,⟨1267650587463442838661190605313,1267650587463442838661190605318⟩),
    (false,⟨1267650593845836104011844425984,1267650593845836104011844425986⟩),
    (true,⟨1267650597037032748737498185728,1267650597037032748737498185729⟩)]

private def previous : List FixedPoint.Line := [
    (true,⟨633825301316903638909397119141,633825301316903638909601906728⟩),
    (true,⟨896364337575336852639730852999,896364337575336852639875659690⟩),
    (false,⟨1065962848044447505763739675293,1065962848044447505763825777865⟩)] ++ common

private def finalRows : List FixedPoint.Line := [
    (false,⟨633825299721305309501881371438,633825299721305309502086159026⟩),
    (false,⟨896364335318820054392537511154,896364335318820054392682317845⟩),
    (true,⟨1065962845360981673749252267012,1065962845360981673749338369585⟩)] ++ common

private theorem verified : FixedPoint.checks scale base previous=true ∧
    FixedPoint.checks scale base finalRows=true := by decide +kernel

open private high_one from PhysicalPnp.FixedSearchCrossingFiles

private theorem read_digits (w : Word) (n : ℕ) (top : w.dropLast++[true]=w)
    (value : w.foldr Nat.bit 0=n) : w=Nat.bits n := by
  have fit := (high_one w.dropLast).2
  rw [top,value] at fit
  exact fit.symm

private theorem digits : previous.map Prod.fst=Nat.bits 275341363 ∧
    finalRows.map Prod.fst=Nat.bits 275341364 :=
  ⟨read_digits _ _ (by decide +kernel) (by decide +kernel),
    read_digits _ _ (by decide +kernel) (by decide +kernel)⟩

/-- Certificates computed with 29 binary digits per exponent. Both
intervals are expressed as numerators over the common denominator 2^100. -/
theorem adjacent_intervals :
    FixedPoint.power scale base 275341363=⟨633825301316903638909397119141,633825301316903638909601906728⟩ ∧
    FixedPoint.power scale base 275341364=⟨633825299721305309501881371438,633825299721305309502086159026⟩ := by
  constructor
  · unfold FixedPoint.power
    rw [←digits.1,FixedPoint.checked scale base previous verified.1]
    rfl
  · unfold FixedPoint.power
    rw [←digits.2,FixedPoint.checked scale base finalRows verified.2]
    rfl

private theorem compare_halves (u v : ℝ)
    (left : 633825301316903638909397119141≤1267650600228229401496703205376*u)
    (right : 1267650600228229401496703205376*v≤633825299721305309502086159026) :
    1/2<u ∧ v<1/2 := by constructor <;> linarith

theorem adjacent :
    1/2<(1-(177147:ℝ)/2^46)^275341363 ∧ (1-(177147:ℝ)/2^46)^275341364<1/2 := by
  have pre:=FixedPoint.power_contains (D:=scale) (by decide) exactly 275341363
  have stop:=FixedPoint.power_contains (D:=scale) (by decide) exactly 275341364
  rw [adjacent_intervals.1] at pre
  rw [adjacent_intervals.2] at stop
  have scale_eq : (scale:ℝ)=1267650600228229401496703205376 := by norm_num [scale]
  have small:=pre.1
  have large:=stop.2
  dsimp only at small large
  rw [scale_eq] at small large
  exact compare_halves _ _ small large

/-- Exact minimum number of independent preparations at the stated rate. -/
theorem threshold (q : ℕ) : (1-(177147:ℝ)/2^46)^q≤1/2 ↔ 275341364≤q := by
  have nonneg : 0≤1-(177147:ℝ)/2^46 := by norm_num
  have subunit : 1-(177147:ℝ)/2^46≤1 := by norm_num
  constructor
  · intro ok
    by_contra! early
    have before : q≤275341363 := by omega
    exact (not_lt_of_ge ok) (adjacent.1.trans_le (pow_le_pow_of_le_one nonneg subunit before))
  · intro enough
    exact (pow_le_pow_of_le_one nonneg subunit enough).trans adjacent.2.le

/-- For the two 165-bit public files, this many independently prepared
flags are necessary and sufficient even for a collective quantum effect. -/
theorem physical_threshold (q : ℕ) :
    (∃E : FixedSearchFingerprint.Effect (VerifierMaskFlagMeasurement.Transcript q),
      VerifierMaskFlagMeasurement.probability E (VerifierMaskFlagDensity.matrix (file 0 false))≤1/3 ∧
      2/3≤VerifierMaskFlagMeasurement.probability E (VerifierMaskFlagDensity.matrix (file 0 true))) ↔
      275341364≤q := by
  rw [quantum_iff]
  change (1-(3/16:ℝ)^11/4)^q≤1/2 ↔ _
  rw [show (3/16:ℝ)^11/4=177147/2^46 by norm_num]
  exact threshold q

end PhysicalPnp.VerifierMaskMatchedFlags
