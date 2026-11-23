import PhysicalPnp.ParityShareReadout
import PhysicalPnp.Gibbs

/-! A local Hamiltonian for binary SAT whose equilibrium law has
uniform two-spin marginals at every positive rational fugacity. -/

namespace PhysicalPnp.ParityShareSAT

open ParityShareReadout
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

def energy (F : Formula n) (x : Micro n) := HotReadout.violations F (decode x)

def addresses (c : CNF.Clause (Fin n)) : List (Site n) :=
  c.flatMap fun l=>[(l.1,0),(l.1,1),(l.1,2)]

theorem width (c : CNF.Clause (Fin n)) : (addresses c).length=3*c.length := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [addresses,List.length_cons] at ih ⊢; omega

theorem local_term (c : CNF.Clause (Fin n)) (x y : Micro n)
    (agree : ∀p∈addresses c,x p=y p) : c.eval (decode x)=c.eval (decode y) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have h (j : Fin 3) : x (l.1,j)=y (l.1,j) := agree _ (by fin_cases j <;> simp [addresses])
    have head : decode x l.1=decode y l.1 := by simp [decode,h]
    have tail := ih (fun p hp=>agree p (by simp [addresses] at hp ⊢; exact Or.inr (Or.inr (Or.inr hp))))
    simp only [CNF.Clause.eval,List.any_cons] at tail ⊢
    rw [head,tail]

theorem terms (F : Formula n) (x : Micro n) :
    energy F x=(F.map fun c=>if c.eval (decode x) then 0 else 1).sum := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    cases h : c.eval (decode x) <;> simp [energy,HotReadout.violations,h] at ih ⊢ <;> omega

theorem raw (w : Word) : HistoryCNF.BinarySAT w ↔ ∃x,energy (ClauseParityFixedInput.board w) x=0 := by
  rw [ClauseParityFixedInput.sat_iff]
  constructor
  · rintro ⟨a,ok⟩
    exact ⟨assemble a (fun _=>(false,false)),(HotReadout.violations_zero ..).mpr (by rwa [decode_assemble])⟩
  · rintro ⟨x,h⟩
    exact ⟨decode x,(HotReadout.violations_zero ..).mp h⟩

theorem resources (w : Word) :
    Fintype.card (Site (ClauseParityFixedInput.spinCount w.length))=6*(w.length+1) ∧
    (ClauseParityFixedInput.board w).length=18*(w.length+1) ∧
    ∀c∈ClauseParityFixedInput.board w,(addresses c).length≤9 := by
  refine ⟨?_,ClauseParityFixedInput.board_length w,fun c hc=>?_⟩
  · simp [Site,ClauseParityFixedInput.spinCount]; omega
  · rw [width]; have := ClauseParityFixedInput.board_width w c hc; omega

theorem partition (F : Formula n) (q : ℚ) :
    Gibbs.partition (energy F) q=4^n*Gibbs.partition (HotReadout.violations F) q := by
  simpa only [total,energy,Gibbs.partition] using
    (ParityShareReadout.partition (fun z : Logical n=>q^HotReadout.violations F z))

theorem warm_pair (F : Formula n) (q : ℚ) (pos : 0<q) (p r : Site n) (ne : p≠r) (a b : Bool) :
    pairMass (fun z=>q^HotReadout.violations F z) p r a b/Gibbs.partition (energy F) q=1/4 := by
  let weights := fun z : Logical n=>q^HotReadout.violations F z
  have nonzero : 0<total weights := by
    rw [ParityShareReadout.partition]
    exact mul_pos (by positivity) (Gibbs.partition_pos (HotReadout.violations F) pos)
  simpa only [weights,total,Gibbs.partition,energy] using probability weights nonzero p r ne a b

def logicalMass (w : Logical n→ℚ) (i : Fin n) (b : Bool) :=
  ∑ x : Micro n,if decode x i=b then w (decode x) else 0

/-- Reading the three shares of one spin gives its original probability. -/
theorem logical_ratio (w : Logical n→ℚ) (i : Fin n) (b : Bool) :
    logicalMass w i b/total w=(∑z,if z i=b then w z else 0)/(∑z,w z) := by
  have num := ParityShareReadout.partition (fun z=>if z i=b then w z else 0)
  change logicalMass w i b=_ at num
  rw [num,ParityShareReadout.partition]
  exact mul_div_mul_left _ _ (by positivity)

def control (yes : Bool) : Formula 1 :=
  if yes then [[(0,true)]] else [[(0,true)],[(0,false)]]

theorem control_energy : ∀(yes : Bool) (z : Logical 1),
    HotReadout.violations (control yes) z=if yes && z 0 then 0 else 1 := by decide +kernel

theorem control_min (yes : Bool) : (∃x,energy (control yes) x=0) ↔ yes=true := by
  constructor
  · rintro ⟨x,h⟩
    change HotReadout.violations _ _=0 at h
    rw [control_energy] at h
    cases yes <;> simp_all
  · rintro rfl
    exact ⟨assemble (fun _=>true) (fun _=>(false,false)),by simp [energy,decode_assemble,control_energy]⟩

theorem control_triple : ∀yes : Bool,
    logicalMass (fun z=>(3/4:ℚ)^HotReadout.violations (control yes) z) 0 true /
      total (fun z=>(3/4:ℚ)^HotReadout.violations (control yes) z)=if yes then 4/7 else 1/2 := by
  intro yes
  rw [logical_ratio]
  revert yes
  decide +kernel

end PhysicalPnp.ParityShareSAT
