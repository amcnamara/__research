import PhysicalPnp.ClauseWalshBounds

/-! Executable compilation with a meter for public list records, finite
support comparisons/updates, and integer arithmetic operations. The shared
power-of-two scale uses repeated doubling, with each doubling charged. -/

namespace PhysicalPnp.ClauseWalsh

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open private gather gather_value gather_work from PhysicalPnp.ClauseEnergyPolynomialCost

def widthMeter : Formula n→Meter ℕ
  | [] => ⟨0,1⟩
  | c::F =>
    let t := widthMeter F
    ⟨max c.length t.value,t.work+c.length+1⟩

theorem width_value (F : Formula n) : (widthMeter F).value=width F := by
  induction F with | nil => rfl | cons c F ih => simp [widthMeter,width,ih]

theorem width_work (F : Formula n) (W : ℕ) (h : ∀ c∈F,c.length≤W) :
    (widthMeter F).work≤1+F.length*(W+1) := by
  induction F with
  | nil => simp [widthMeter]
  | cons c F ih =>
    have head := h c List.mem_cons_self
    have tail := ih (fun d mem=>h d (List.mem_cons_of_mem _ mem))
    simp only [widthMeter,List.length_cons,Nat.succ_mul]
    omega

def powerMeter : ℕ→Meter ℤ
  | 0 => ⟨1,1⟩
  | k+1 => let t := powerMeter k; ⟨2*t.value,t.work+1⟩

theorem power_spec (k : ℕ) : (powerMeter k).value=(2:ℤ)^k ∧ (powerMeter k).work=k+1 := by
  induction k with | zero => decide | succ k ih => simp [powerMeter,ih,pow_succ,mul_comm]

/-- The previous coefficient list is computed once and used by both
branches. The charge per old record covers copying, membership and support
update, sign application, record construction, and traversal. -/
def emit : CNF.Clause (Fin n)→Meter (Terms n)
  | [] => ⟨[(∅,1)],1⟩
  | (i,b)::cs =>
    let t := emit cs
    ⟨t.value++shifted i (polarity b) t.value,t.work+1+6*t.value.length⟩

theorem emit_value (c : CNF.Clause (Fin n)) : (emit c).value=clause c := by
  induction c with | nil => rfl | cons p c ih => rcases p with ⟨i,b⟩; simp [clause,emit,ih]

theorem emit_work (c : CNF.Clause (Fin n)) : (emit c).work+6=c.length+1+6*2^c.length := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    rcases p with ⟨i,b⟩
    simp only [emit,emit_value,clause_size,List.length_cons,pow_succ]
    omega

def rawMeter (W : ℕ) : Formula n→Meter (Terms n)
  | [] => ⟨[],1⟩
  | c::F =>
    let p := emit c
    let d := powerMeter (W-c.length)
    let t := rawMeter W F
    ⟨liftScale d.value p.value++t.value,
      p.work+d.work+t.work+c.length+4+3*p.value.length⟩

theorem raw_value (W : ℕ) (F : Formula n) : (rawMeter W F).value=rawAt W F := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [rawMeter,emit_value,power_spec,ih,rawAt]

theorem raw_work (W : ℕ) (F : Formula n) (h : ∀ c∈F,c.length≤W) :
    (rawMeter W F).work≤1+F.length*(2*W+9*2^W+6) := by
  induction F with
  | nil => simp [rawMeter]
  | cons c F ih =>
    have small := h c List.mem_cons_self
    have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) small
    have tail := ih (fun d mem=>h d (List.mem_cons_of_mem _ mem))
    have cost := emit_work c
    simp only [rawMeter,emit_value,power_spec,clause_size,List.length_cons]
    rw [Nat.succ_mul F.length (2*W+9*2^W+6)]
    omega

def compileMeter (F : Formula n) : Meter (Terms n) :=
  let w := widthMeter F
  let p := rawMeter w.value F
  let t := gather p.value p.value
  ⟨t.value,w.work+p.work+t.work⟩

theorem compiler_value (F : Formula n) : (compileMeter F).value=table F := by
  rw [compileMeter,width_value,raw_value,gather_value]
  rfl

def workCap (m W : ℕ) :=
  let N := m*2^W
  2+m*(3*W+9*2^W+7)+N*(3*N+3)

theorem compiler_work (F : Formula n) (W : ℕ) (h : ∀ c∈F,c.length≤W) :
    (compileMeter F).work≤workCap F.length W := by
  let w := width F
  have hd := width_le F W h
  have pwr := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hd
  have scanning := width_work F W h
  have rawSteps := raw_work w F (width_spec F)
  have rawCap : (rawMeter w F).work≤1+F.length*(2*W+9*2^W+6) :=
    rawSteps.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp [w]; omega)) 1)
  have len := raw_size F W h w
  have coll := gather_work (raw F) (raw F)
  have collCap : (gather (raw F) (raw F)).work≤(F.length*2^W)*(3*(F.length*2^W)+3) := by
    exact coll.trans (Nat.mul_le_mul len (by change 2*(rawAt w F).length+(rawAt w F).length+3≤_; omega))
  simp only [compileMeter,width_value,raw_value,workCap]
  change (widthMeter F).work+(rawMeter w F).work+(gather (raw F) (raw F)).work≤_
  nlinarith only [scanning,rawCap,collCap]

theorem compiler_work_three (F : Formula n) (h : ∀ c∈F,c.length≤3) :
    (compileMeter F).work≤2+88*F.length+8*F.length*(24*F.length+3) := by
  have t := compiler_work F 3 h
  dsimp [workCap] at t
  nlinarith only [t]

def siteBits (n : ℕ) := (n+1).log2+1

theorem site_fits (i : Fin n) : i.val<2^(siteBits n) :=
  i.isLt.trans (Nat.lt_succ_self n |>.trans (@Nat.lt_log2_self (n+1)))

/-- Signed-magnitude coefficient payload plus the list of support addresses;
list framing and address traversal are separate from this bit count. -/
theorem payload_bound (F : Formula n) (t : Term n) (mem : t∈table F) :
    t.1.card*siteBits n+(t.2.natAbs.log2+1)+1≤
      width F*siteBits n+magnitudeBits F+1 := by
  obtain ⟨supp,z⟩ := record_bounds F t.1 t.2 mem
  have nat : t.2.natAbs≤F.length*2^(width F) := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,scale] using z
  have bits : t.2.natAbs.log2≤(F.length*2^(width F)).log2 := by
    by_cases zero : t.2.natAbs=0
    · simp [zero]
    · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le zero).trans nat)
  have addresses := Nat.mul_le_mul_right (siteBits n) supp
  unfold magnitudeBits
  omega

end PhysicalPnp.ClauseWalsh
