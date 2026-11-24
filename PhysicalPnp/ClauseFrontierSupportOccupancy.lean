import PhysicalPnp.ClauseFrontierSupportReadout
import PhysicalPnp.FixedSearchLast
import PhysicalPnp.TourSwitchClauseTracePrecision

/-! Give every legal hidden setting equal statistical weight with the selector
pinned false. The actual guard bit has a rare new value on a unique-witness
file, even though its ideal support projector jumps by one half. -/
namespace PhysicalPnp.ClauseFrontierSupportReadout

open Std.Sat
open ClauseFrontierSemantic
open private spelled written from PhysicalPnp.FixedSearchLast
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy
namespace Occupancy

def numeric (x : Fin n → Bool) (i : ℕ) := if h : i<n then x ⟨i,h⟩ else false

theorem numeric_eval (F : CNF (Fin n)) (x : Fin n → Bool) :
    (BinarySATRaw.meaning (spelled F)).eval (numeric x) = F.eval x := by
  have parsed := BinarySATRaw.parse_code (spelled F)
  rw [written,HistoryCNF.parse_serialize,Option.some.injEq] at parsed
  rw [←parsed,CNF.eval_relabel]
  have eq : numeric x ∘ Fin.val = x := funext fun i => by simp [numeric,i.isLt]
  rw [eq]

def live (F : CNF (Fin n)) (b : Bool) (x : Fin n → Bool) :=
  branch (board (spelled F)) tag false (TotalWitnessBit.Guard.extend b (numeric x))

theorem live_eq (F : CNF (Fin n)) (b : Bool) (x : Fin n → Bool) :
    live F b x = (b || F.eval x) := by
  simp [live,branches,TotalWitnessBit.Guard.extend_zero,TotalWitnessBit.Guard.old_extend,numeric_eval]

def fiber (F : CNF (Fin n)) (b : Bool) := Finset.univ.filter fun x => live F b x

theorem fiber_on (F : CNF (Fin n)) : (fiber F true).card = 2^n := by
  simp [fiber,live_eq]

theorem fiber_off (F : CNF (Fin n)) :
    fiber F false = Finset.univ.filter (fun x => F.eval x) := by simp [fiber,live_eq]

/-- The visible false population when legal pairs of bit and hidden setting
are drawn uniformly. Each original hidden variable is counted exactly once. -/
noncomputable def falseMass (F : CNF (Fin n)) : ℝ :=
  (fiber F false).card / ((fiber F true).card + (fiber F false).card : ℝ)

namespace Pair
open TourSwitchClauseRouter.RareSector (formula target eval file file_verdict word_bound)

def raw (n : ℕ) (sign : Bool) := output (spelled (formula n sign))

theorem reduced (n : ℕ) (sign : Bool) : raw n sign = reduce (file n sign) := by
  rw [raw,←reduce_code,written]
  rfl

theorem bits (n : ℕ) (sign : Bool) : (raw n sign).length+1 ≤ 148*(n+1)^2 := by
  rw [reduced]
  have little := reduce_size (file n sign)
  have original := word_bound n sign
  have positive : 1 ≤ (n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  omega

theorem count (n : ℕ) (sign : Bool) :
    (fiber (formula n sign) false).card = if sign then 1 else 0 := by
  rw [fiber_off]
  cases sign
  · simp [eval]
  · have same : (Finset.univ.filter (fun x => (formula n true).eval x)) = {target n} := by
      ext x
      simp [eval]
    rw [same]
    simp

theorem mass (n : ℕ) (sign : Bool) :
    falseMass (formula n sign) = if sign then 1/((2:ℝ)^(n+1)+1) else 0 := by
  cases sign <;> simp [falseMass,fiber_on,count]

theorem support (n : ℕ) (sign : Bool) :
    response (spelled (formula n sign)) = if sign then 1 else 1/2 := by
  rw [response_eq,written]
  exact congrArg (fun s : Bool => if s then (1:ℚ) else 1/2) (file_verdict n sign)

theorem scale (C d : ℕ) : ∃ start, ∀ n ≥ start, ∀ sign,
    2*C*((raw n sign).length+1)^d < 2^(n+1) := by
  obtain ⟨N,large⟩ := Filter.eventually_atTop.mp (pow_dominates (2*C*148^d) (2*d))
  refine ⟨N,?_⟩
  intro n hn sign
  calc
    _ ≤ 2*C*(148*(n+1)^2)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bits n sign) _)
    _ = (2*C*148^d)*(n+1)^(2*d) := by rw [mul_pow,pow_mul]; ring
    _ < _ := large (n+1) (by omega)

end Pair
end Occupancy
end PhysicalPnp.ClauseFrontierSupportReadout
