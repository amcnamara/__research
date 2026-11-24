import PhysicalPnp.ShellSerialNativeSweep
import Mathlib.Data.Fintype.Pi

/-! Relate the simulator's ambient slots to actual surface hardware. The
arithmetic bound on cursor operations has one exponent independent of ambient
dimension. A family that changes dimension also needs a uniform transition
evaluator, since the present fixed-dimensional program stores its ports in
finite control. -/

namespace PhysicalPnp.ShellSerial

local instance (d m : ℕ) : DecidablePred (fun p : Coord d m => ¬Interior p) :=
  fun p => decidable_of_iff (exposed p = true) (exposed_iff p)

def surfaceSites (d m : ℕ) := Fintype.card (Site d m)

private def faceCoord (m : ℕ) (high : Bool) : Fin (m+2) := if high then Fin.last (m+1) else 0

private def face (d m : ℕ) (x : Bool × Coord (d+1) m) : Site (d+2) m :=
  ⟨Fin.cons (faceCoord m x.1) x.2, fun h => by
    have first := h 0
    cases eq : x.1 <;> simp [faceCoord, eq] at first⟩

private theorem face_injective (d m : ℕ) : Function.Injective (face d m) := by
  rintro ⟨s,p⟩ ⟨t,q⟩ eq
  have first := congrArg (fun z : Site (d+2) m => (z.val 0).val) eq
  have bit : s=t := by cases s <;> cases t <;> simp_all [face, faceCoord]
  have coords : p=q := funext (fun i => congrArg (fun z : Site (d+2) m => z.val i.succ) eq)
  exact Prod.ext bit coords

theorem two_faces (d m : ℕ) : 2*(m+2)^(d+1) ≤ surfaceSites (d+2) m := by
  simpa [surfaceSites, Coord] using Fintype.card_le_of_injective (face d m) (face_injective d m)

private theorem dimension_factor (d m : ℕ) : d+3 ≤ 3*(m+2)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have positive : 1 ≤ (m+2)^d := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- Every slot and every port visit fits a quadratic surface-site bound
per round, simultaneously for all sides and all ambient dimensions ≥ 2. -/
theorem surface_pass (d m : ℕ) :
    Native.roundCost (d+2) (volume (d+2) m) ≤ 3*(surfaceSites (d+2) m)^2+3 := by
  let b := m+2
  let s := surfaceSites (d+2) m
  have both : 2*b^(d+1) ≤ s := two_faces d m
  have sides := Nat.mul_le_mul both both
  have axes : d+3 ≤ 3*b^d := dimension_factor d m
  have work := Nat.mul_le_mul_left (b^(d+2)) axes
  change 2*(b^(d+2)*((d+2)*2+2))+3 ≤ 3*s^2+3
  calc 2*(b^(d+2)*((d+2)*2+2))+3 = 4*(b^(d+2)*(d+3))+3 := by ring
       _ ≤ 4*(b^(d+2)*(3*b^d))+3 := by omega
       _ = 3*((2*b^(d+1))*(2*b^(d+1)))+3 := by ring
       _ ≤ 3*s^2+3 := by nlinarith

theorem surface_volume (d m : ℕ) : 4 * volume (d+2) m ≤ (surfaceSites (d+2) m)^2 := by
  have sides := two_faces d m
  have shorter : m+2 ≤ (m+2)^(d+1) := by
    rw [pow_succ]
    have h : 1 ≤ (m+2)^d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have area := Nat.mul_le_mul sides ((Nat.mul_le_mul_left 2 shorter).trans sides)
  simpa only [volume, pow_succ (m+2) (d+1), pow_two] using (by
    calc 4*((m+2)^(d+1)*(m+2)) = (2*(m+2)^(d+1))*(2*(m+2)) := by ring
         _ ≤ surfaceSites (d+2) m * surfaceSites (d+2) m := area)

private def pair (a b : Fin (m+2)) : Coord 2 m := ![a,b]

private def side (m : ℕ) (x : (Bool × Bool) × Fin (m+2)) : Site 2 m :=
  let bound := faceCoord m x.1.2
  if x.1.1 then
    ⟨pair x.2 bound, fun h => by
      have v := h 1
      cases eq : x.1.2 <;> simp [pair, bound, faceCoord, eq] at v⟩
  else
    ⟨pair bound x.2, fun h => by
      have v := h 0
      cases eq : x.1.2 <;> simp [pair, bound, faceCoord, eq] at v⟩

private theorem side_surjective (m : ℕ) : Function.Surjective (side m) := by
  intro p
  have exists_wall := (exposed_iff p.val).mpr p.property
  simp only [exposed, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
    beq_iff_eq] at exists_wall
  obtain ⟨i,lo | hi⟩ := exists_wall
  · fin_cases i
    · refine ⟨((false,false),p.val 1),Subtype.ext ?_⟩
      funext j
      fin_cases j <;> simp [side, pair, faceCoord, lo]
      exact lo.symm
    · refine ⟨((true,false),p.val 0),Subtype.ext ?_⟩
      funext j
      fin_cases j <;> simp [side, pair, faceCoord, lo]
      exact lo.symm
  · fin_cases i
    · refine ⟨((false,true),p.val 1),Subtype.ext ?_⟩
      funext j
      fin_cases j <;> simp [side, pair, faceCoord, hi]
      exact hi.symm
    · refine ⟨((true,true),p.val 0),Subtype.ext ?_⟩
      funext j
      fin_cases j <;> simp [side, pair, faceCoord, hi]
      exact hi.symm

theorem four_sides (m : ℕ) : surfaceSites 2 m ≤ 4*(m+2) := by
  simpa [surfaceSites] using Fintype.card_le_of_surjective (side m) (side_surjective m)

/-- The explicit scan of the ambient square already has quadratic cost
in its perimeter. This is a lower bound on this particular simulator. -/
theorem square_pass (m : ℕ) :
    3*(surfaceSites 2 m)^2 ≤ 4*Native.roundCost 2 (volume 2 m) := by
  have bound := four_sides m
  have area := Nat.mul_le_mul bound bound
  simp only [Native.roundCost, volume]
  nlinarith

end PhysicalPnp.ShellSerial
