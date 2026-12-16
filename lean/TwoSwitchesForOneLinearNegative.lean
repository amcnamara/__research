import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Basic

namespace LinearNegative

/-- Only the two output pads occur in the implications between copies. -/
def split (p q r u v a b : Bool) : Bool :=
  (p || q || !u) && (u || r || !a) && (q || r || !v) && (v || p || !b)

/-- Once the remaining old clauses force this triple to fail, all four
fresh sites are pinned. Conversely this choice always extends the triple. -/
theorem exact_pins (p q r u v a b : Bool) (h : (p || q || r) = false) :
    split p q r u v a b = true ↔
    (u = false ∧ v = false ∧ a = false ∧ b = false) := by
  revert h
  revert p q r u v a b
  decide

variable {R : Type*} [CommRing R]

def violations (p q r u v a b : R) : R × R × R × R :=
  ((1-p)*(1-q)*u, (1-u)*(1-r)*a, (1-q)*(1-r)*v, (1-v)*(1-p)*b)

/-- Substitute u=1-r, v=1-p, a=b=1 in the four *formal* indicators.
No Boolean simplification occurs, including on the repeated inputs. -/
theorem projected (p q r : R) :
    violations p q r (1-r) (1-p) 1 1 =
    ((1-p)*(1-q)*(1-r), -(r*r-r), (1-p)*(1-q)*(1-r), -(p*p-p)) ∧
    ((1-r)*(1-r)-(1-r) = r*r-r) := by
  simp only [violations, Prod.mk.injEq]
  exact ⟨⟨trivial, by ring, by ring, by ring⟩, by ring⟩

/-- A cyclic list of implications propagates each positive bit to every
other index. The successor and its transitivity are explicit assumptions
so that unused copies are included. -/
theorem one_value {ι : Type*} (next : ι → ι)
    (cyclic : ∀ i j, ∃ k : ℕ, next^[k] i = j)
    (w : ι → Prop) (step : ∀ i, w i → w (next i)) (i j : ι) : w i ↔ w j := by
  have go : ∀ s t, w s → w t := by
    intro s t h
    obtain ⟨k,hk⟩ := cyclic s t
    rw [← hk]
    clear hk
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  exact ⟨go i j, go j i⟩

end LinearNegative

#print axioms LinearNegative.exact_pins
#print axioms LinearNegative.projected
#print axioms LinearNegative.one_value
