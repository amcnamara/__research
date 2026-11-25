import PhysicalPnp.FoldedPulseInteger

/-! Exact cell-centered free-end differences for the folded pulse.
The J sample centers are (2i+1)/(2J). The shifted Hamiltonian adds
one half to the path Laplacian times J²/(128·16ⁿ) minus the on-site
potential. The path has one neighbor at either endpoint and none when
there is only one cell. A positive common multiplier clears its denominators.

The determinant recurrence starts at 0,1. Sign changes ignore zero minors.
This is the finite symmetric tridiagonal Sturm count, cf. Marques, Riedy
and Vömel, LAPACK Working Note 172, https://netlib.org/lapack/lawnspdf/lawn172.pdf.
The implementation uses integer arithmetic throughout. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Sturm

open RobustWitness (Formula)
open Evaluator.Fixed (ratio)

def center (J i : ℕ) : ℚ := (2*(i:ℚ)+1)/(2*J)
def divisor (n : ℕ) : ℤ := 128*16^n
def scale (n J : ℕ) : ℤ := divisor n*(4*J)
def bond (J : ℕ) : ℤ := 4*(J:ℤ)^3

def degree (J i : ℕ) : ℕ := (decide (0 < i)).toNat + (decide (i+1 < J)).toNat

def diagonal (F : Formula n) (J i : ℕ) : ℤ :=
  let a:=2*(i:ℤ)+1
  let d:=2*(J:ℤ)
  let numerator:=(Integer.report F d a).value
  (degree J i:ℤ)*bond J+divisor n*(d-numerator)

theorem scale_pos (n : ℕ) {J : ℕ} (positive : 0<J) : 0<scale n J := by
  unfold scale divisor
  positivity

theorem bond_exact (n : ℕ) {J : ℕ} (positive : 0<J) :
    ratio (scale n J) (bond J) = (J:ℚ)^2/(128*16^n) := by
  have h:(J:ℚ)≠0:=by exact_mod_cast positive.ne'
  unfold ratio scale divisor bond
  push_cast
  field_simp
  ring

theorem diagonal_exact (F : Formula n) {J : ℕ} (positive : 0<J) (i : ℕ) :
    ratio (scale n J) (diagonal F J i)=
      (degree J i:ℚ)*((J:ℚ)^2/(128*16^n))+1/2-value F (center J i) := by
  have h:(J:ℚ)≠0:=by exact_mod_cast positive.ne'
  have den : 0<2*(J:ℤ):=by positivity
  have site:=Integer.exact_value (K:=ℚ) F den (2*(i:ℤ)+1)
  have point : ratio (2*(J:ℤ)) (2*(i:ℤ)+1)=center J i := by simp [ratio,center]
  rw [point] at site
  rw [←site]
  unfold diagonal ratio scale divisor bond
  push_cast
  field_simp
  ring

/-- Each state stores just the last two minors and their last nonzero
sign. A zero final minor contributes no strict negative eigenvalue. -/
structure Scan where
  prev : ℤ
  curr : ℤ
  negative : Bool
  changes : ℕ
  zeros : ℕ
  deriving Repr, DecidableEq

def start : Scan := ⟨0,1,false,0,0⟩
def advance (squaredBond a : ℤ) (s : Scan) : Scan :=
  let z:=a*s.curr-squaredBond*s.prev
  if z=0 then ⟨s.curr,0,s.negative,s.changes,s.zeros+1⟩ else
    let neg:=decide (z<0)
    ⟨s.curr,z,neg,s.changes+(neg != s.negative).toNat,s.zeros⟩

def run (e : ℤ) (rows : List ℤ) :=
  rows.foldl (fun q a=>advance (e^2) a q) start

def report (F : Formula n) (J : ℕ) : Scan :=
  let squaredBond:=(bond J)^2
  (List.range J).foldl (fun q i=>advance squaredBond (diagonal F J i) q) start

def raw (w : Word) (J : ℕ) : Scan :=
  let b:=RobustWitness.load w
  report b.source J

theorem report_rows (F : Formula n) (J : ℕ) :
    report F J=run (bond J) ((List.range J).map (diagonal F J)) := by
  simp [report,run,List.foldl_map]

theorem next_minor (s : Scan) (a squaredBond : ℤ) : (advance squaredBond a s).curr=a*s.curr-squaredBond*s.prev := by
  by_cases h:a*s.curr-squaredBond*s.prev=0 <;> simp [advance,h]

theorem prev_minor (s : Scan) (a squaredBond : ℤ) : (advance squaredBond a s).prev=s.curr := by
  by_cases h:a*s.curr-squaredBond*s.prev=0 <;> simp [advance,h]

theorem zero_followed {s : Scan} {e : ℤ} (nz : e≠0) (zero : s.curr=0) (prior : s.prev≠0)
    (a : ℤ) : (advance (e^2) a s).curr= -(e^2)*s.prev ∧ (advance (e^2) a s).curr≠0 := by
  rw [next_minor,zero]
  simp [nz,prior]

end PhysicalPnp.FoldedSAT.Pulse.Sturm
