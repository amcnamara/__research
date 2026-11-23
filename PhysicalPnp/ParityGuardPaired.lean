import PhysicalPnp.ParityGuardBinaryOffset
import PhysicalPnp.ParityGuardPrecision

/-! Program two positive strength settings per microscopic parity pair.
Add one guard pin per pair as reserve against an independent shared
half-unit offset on each pair. The unary meter calibration stays fixed. -/

namespace PhysicalPnp.ParityGuardPaired

open ParityGuardBinary (level raise group)
open ParityGuardPrecision (signed spin observed reserve)

abbrev Pair (I : Type*) (R : ℕ) := I × Fin R

def setting (c : I→ℤ) (side : Bool) (p : Pair I R) : ℚ := level (raise (c p.1) side) p.2
def readPair (q : I→Bool) (p : Pair I R) := q p.1

theorem setting_range (c : I→ℤ) (side : Bool) (p : Pair I R) :
    1≤setting c side p ∧ setting c side p≤2 := by
  unfold setting level
  split <;> norm_num

theorem nominal [Fintype I] (R : ℕ) (c : I→ℤ) (bound : ∀i,|c i|≤R) (q : I→Bool) :
    signed (setting c false) (setting c true) (readPair q : Pair I R→Bool)=
      ∑i,(c i:ℚ)*spin (q i) := by
  have levels (i : I) (b : Bool) : (∑j : Fin R,setting c b (i,j))=(group R (c i) b:ℚ) := by
    unfold setting group
    exact_mod_cast ParityGuardBinary.levels (raise (c i) b) R (ParityGuardBinary.raised_le R _ (bound i) b)
  simp only [signed,Fintype.sum_prod_type,readPair]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,levels,levels,←Int.cast_sub,ParityGuardBinary.difference]

/-- The second and third terms are the fixed calibration of the unary
bank and its programmed field. The bank has 2R individual records. -/
def reading [Fintype I] (c₀ : ℤ) (c : I→ℤ) (δ : Pair I R→ℚ) (q : I→Bool) (g : Bool) : ℚ :=
  observed (reserve (Pair I R)) (fun i=>setting c false i+δ i) (fun i=>setting c true i+δ i)
    (readPair q) g+3*R+(3*R-(c₀:ℚ))*spin g

theorem active [Fintype I] (c₀ : ℤ) (c : I→ℤ) (δ : Pair I R→ℚ) (q : I→Bool)
    (bound : ∀i,|c i|≤R) :
    reading c₀ c δ q true=(c₀:ℚ)+∑i,(c i:ℚ)*spin (q i) := by
  rw [reading,ParityGuardPrecision.active,ParityGuardPrecision.shared,nominal R c bound]
  simp only [ParityGuardPrecision.spin_on]
  ring

theorem inactive [Fintype I] (c₀ : ℤ) (c : I→ℤ) (δ : Pair I R→ℚ) (q : I→Bool)
    (bounded₀ : |c₀|≤R) (bound : ∀i,|c i|≤R) (small : ∀p,|δ p|≤1/2) :
    (c₀:ℚ)+(∑i,(c i:ℚ)*spin (q i))+2≤reading c₀ c δ q false := by
  have h := (ParityGuardPrecision.half_unit (setting c false) (setting c true) δ
    (setting_range c false) (setting_range c true) small (readPair q)).2.2
  rw [nominal R c bound] at h
  have upper : (c₀:ℚ)≤R := by exact_mod_cast (abs_le.mp bounded₀).2
  simp only [reading,ParityGuardPrecision.spin_off,mul_one]
  linarith [show (0:ℚ)≤R by positivity]

end PhysicalPnp.ParityGuardPaired
