import PhysicalPnp.HotReadout

/-! Identifiability of a finite integer-energy Hamiltonian from a full exact
thermal distribution, and equally sized CNFs with indistinguishable normalized laws. -/

namespace PhysicalPnp.ThermalNormalization

open Std.Sat HotReadout

variable {A : Type*} [Fintype A] [Nonempty A]

def point (E : A → ℕ) (z : ℚ) (a : A) := z^E a / Gibbs.partition E z

theorem exact_normalization (E : A → ℕ) {z : ℚ} (pos : 0<z) (a : A) :
    z^E a / point E z a = Gibbs.partition E z := by
  have hp := (pow_pos pos (E a)).ne'
  have hZ := (Gibbs.partition_pos E pos).ne'
  unfold point
  field_simp

/-- At any strictly positive finite inverse temperature, the normalized law determines
every energy difference, and energy differences determine the entire law. -/
theorem same_law_iff (E F : A → ℕ) {z : ℚ} (pos : 0<z) (lt : z<1) :
    (∀ a, point E z a = point F z a) ↔ ∀ a b, E a + F b = F a + E b := by
  have eZ := (Gibbs.partition_pos E pos).ne'
  have fZ := (Gibbs.partition_pos F pos).ne'
  constructor
  · intro same a b
    have ratios := congrArg₂ (fun x y : ℚ => x/y) (same a) (same b)
    simp only [point,div_div_div_cancel_right₀ eZ,div_div_div_cancel_right₀ fZ] at ratios
    have equal := (div_eq_div_iff (pow_pos pos (E b)).ne' (pow_pos pos (F b)).ne').mp ratios
    rw [← pow_add, ← pow_add] at equal
    exact (show StrictAnti (fun n : ℕ => z^n) from fun _ _ => pow_lt_pow_right_of_lt_one₀ pos lt).injective equal
  · intro same a
    apply (div_eq_div_iff eZ fZ).mpr
    simp only [Gibbs.partition, Finset.mul_sum, ← pow_add]
    exact Finset.sum_congr rfl fun b _ => congrArg (fun n : ℕ => z^n) (same a b)

theorem common_reference (E F : A → ℕ) {z : ℚ} (pos : 0<z) (lt : z<1) (a : A)
    (ref : E a = F a) (law : ∀ b, point E z b = point F z b) : E = F := by
  funext b
  have h := (same_law_iff E F pos lt).mp law b a
  omega

omit [Nonempty A] in
theorem constant_shift (E : A → ℕ) (k : ℕ) {z : ℚ} (pos : 0<z) (a : A) :
    point (fun x => E x+k) z a = point E z a := by
  have hk := (pow_pos pos k).ne'
  simp only [point,Gibbs.partition,pow_add,← Finset.sum_mul]
  apply mul_div_mul_right _ _ hk

/-- Two length-two clauses can add zero or one to every assignment. Both versions
use two copies of the same variable in every clause and have the same literal count. -/
def pad {α : Type*} (i : α) (shift : Bool) (f : CNF α) : CNF α :=
  if shift then [(i,true),(i,true)] :: [(i,false),(i,false)] :: f
  else [(i,true),(i,false)] :: [(i,false),(i,true)] :: f

theorem pad_size {α : Type*} (i : α) (s : Bool) (f : CNF α) :
    (pad i s f).length = f.length+2 ∧
    ((pad i s f).map List.length).sum = (f.map List.length).sum+4 := by
  cases s <;> simp [pad] <;> omega

theorem pad_energy {α : Type*} (i : α) (s : Bool) (f : CNF α) (a : α → Bool) :
    violations (pad i s f) a = violations f a + (if s then 1 else 0) := by
  cases s <;> cases h : a i <;> simp [pad,violations,h]

theorem pad_satisfies {α : Type*} (i : α) (s : Bool) (f : CNF α) (a : α → Bool) :
    (pad i s f).eval a = true ↔ s = false ∧ f.eval a = true := by
  rw [← violations_zero, pad_energy, ← violations_zero]
  cases s <;> simp

/-- Even the exact probabilities at every positive fugacity agree on these hidden
formula encodings. One formula is satisfiable whenever f is, the other is always unsatisfiable. -/
theorem pad_laws {α : Type*} [Fintype α] [DecidableEq α] (i : α) (f : CNF α) {z : ℚ} (pos : 0<z) (a : α → Bool) :
    point (violations (pad i true f)) z a = point (violations (pad i false f)) z a := by
  have yes : violations (pad i false f) = violations f := by funext x; simp [pad_energy]
  have no : violations (pad i true f) = fun x => violations f x + 1 := by funext x; simp [pad_energy]
  rw [yes,no]
  exact constant_shift _ 1 pos a

end PhysicalPnp.ThermalNormalization
