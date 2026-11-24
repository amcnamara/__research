import PhysicalPnp.TourSwitchLayers
import Mathlib.Data.ZMod.Basic

/-! The return map on cyclically numbered lanes is a translation or a
reflection. Its full-cycle test has an executable modular inverse search.
The small moduli are included. -/
namespace PhysicalPnp.TourSwitchTranslation

abbrev Lane (s : ℕ) := Fin (s+1)

def signed (negative : Bool) (x : Lane s) : Lane s := if negative then -x else x

structure Motion (s : ℕ) where
  negative : Bool
  offset : Lane s
  deriving DecidableEq

def Motion.perm (t : Motion s) : Equiv.Perm (Lane s) where
  toFun x := signed t.negative x + t.offset
  invFun x := signed t.negative (x-t.offset)
  left_inv x := by cases t.negative <;> simp [signed]
  right_inv x := by cases t.negative <;> simp [signed]

def unitMotion (s : ℕ) : Motion s := ⟨false,0⟩

/-- The first argument is encountered first in a traversal. -/
def followed (t u : Motion s) : Motion s :=
  ⟨t.negative ^^ u.negative, signed u.negative t.offset + u.offset⟩

theorem followed_perm (t u : Motion s) : (followed t u).perm = u.perm*t.perm := by
  obtain ⟨f,a⟩ := t
  obtain ⟨g,b⟩ := u
  apply Equiv.ext
  intro i
  cases f <;> cases g <;> simp [Motion.perm,followed,signed,add_assoc,neg_add,add_comm,add_left_comm]

theorem unit_perm (s : ℕ) : (unitMotion s).perm = 1 := by ext; simp [Motion.perm,unitMotion,signed]

def inverseTest (r : Lane s) : Bool := (List.finRange (s+1)).any fun k => r*k == 1

theorem inverse_iff (r : Lane s) : inverseTest r = true ↔ IsUnit r := by
  simp [inverseTest,List.any_eq_true,isUnit_iff_exists_inv]

theorem coprime_iff (r : Lane s) : inverseTest r = true ↔ r.val.Coprime (s+1) := by
  rw [inverse_iff]
  have val : (r.val : ZMod (s+1)) = r := by change (r.val : Fin (s+1))=r; simp
  change IsUnit (r : ZMod (s+1)) ↔ _
  exact (iff_of_eq (congrArg IsUnit val.symm)).trans (ZMod.isUnit_iff_coprime _ _)

theorem shift_pow (r i : Lane s) (n : ℕ) :
    ((Motion.perm ⟨false,r⟩)^n) i = i+(n : Lane s)*r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change (i+(n:Lane s)*r)+r=i+((n+1:ℕ):Lane s)*r
    rw [Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem rotation_iff (r : Lane s) :
    (Motion.perm ⟨false,r⟩).IsCycleOn Set.univ ↔ inverseTest r = true := by
  rw [inverse_iff,isUnit_iff_exists_inv]
  constructor
  · intro single
    obtain ⟨k,_,hit⟩ := (single.2 (Set.mem_univ 0) (Set.mem_univ 1)).exists_pow_eq'
    refine ⟨(k : Lane s),?_⟩
    simpa [shift_pow,mul_comm] using hit
  · rintro ⟨k,inv⟩
    refine ⟨(Motion.perm ⟨false,r⟩).bijective.bijOn_univ,?_⟩
    intro i _ j _
    let u : Lane s := (j-i)*k
    refine ⟨(u.val : ℤ),?_⟩
    rw [zpow_natCast,shift_pow,Fin.cast_val_eq_self]
    change i+(j-i)*k*r=j
    rw [mul_assoc,mul_comm k r,inv,mul_one]
    abel

def accepts (t : Motion s) : Bool := (!t.negative || decide (s+1 ≤ 2)) && inverseTest t.offset

private theorem reflection_small {r : Lane s} (tour : (Motion.perm ⟨true,r⟩).IsCycleOn Set.univ) : s+1 ≤ 2 := by
  have allLanes : (Motion.perm ⟨true,r⟩).IsCycleOn (↑(Finset.univ : Finset (Lane s))) := by simpa using tour
  have twice : ((Motion.perm ⟨true,r⟩)^2) 0 = 0 := by simp [pow_two,Equiv.Perm.mul_apply,Motion.perm,signed]
  have divides := (allLanes.pow_apply_eq (Finset.mem_univ (0 : Lane s))).1 twice
  have small := Nat.le_of_dvd (by decide : 0<2) divides
  simpa [Lane] using small

theorem accepts_iff (t : Motion s) : accepts t = true ↔ t.perm.IsCycleOn Set.univ := by
  obtain ⟨f,r⟩ := t
  cases f
  · simpa [accepts] using (rotation_iff r).symm
  · by_cases h : s+1 ≤ 2
    · have eq : (Motion.perm ⟨true,r⟩) = (Motion.perm ⟨false,r⟩) := by
        apply Equiv.ext
        intro x
        have neg : -x=x := by
          have bound : s ≤ 1 := by omega
          interval_cases s <;> fin_cases x <;> decide
        simp [Motion.perm,signed,neg]
      simpa [accepts,h,eq] using (rotation_iff r).symm
    · simp only [accepts,Bool.not_true,decide_eq_false h,Bool.false_or,Bool.false_and,Bool.false_eq_true,
        false_iff]
      exact fun tour => h (reflection_small tour)

end PhysicalPnp.TourSwitchTranslation
