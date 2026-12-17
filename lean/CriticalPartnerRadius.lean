import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

namespace CriticalPartnerRadius

-- Each pivot on three distinct names has odd weight. Applying total parity
-- to the sum for a row hit twice would give this impossible identity.
theorem twoHits (c p q : ZMod 2) (hc : c = 1) (hp : p = 1) (hq : q = 1)
    (eq : c = p + q) : False := by
  rw [hc, hp, hq] at eq
  exact (by decide : (1 : ZMod 2) ≠ 1 + 1) eq

variable {I : Type*}

theorem survives (far : ℕ → I → Prop) (near : I → I → Prop)
    (live : ℕ → I → Prop)
    (lower : ∀ d i, far (d+1) i → far d i)
    (neighbor : ∀ d i j, far (d+1) i → near i j → far d j)
    (start : ∀ i, far 0 i → live 0 i)
    (step : ∀ d i, far 0 i → live d i → (∀ j, near i j → live d j) → live (d+1) i)
    (d : ℕ) (i : I) (hi : far d i) : live d i := by
  have weaken (n : ℕ) (x : I) (h : far n x) : far 0 x := by
    induction n with
    | zero => exact h
    | succ m ih => exact ih (lower m x h)
  induction d generalizing i with
  | zero => exact start i hi
  | succ n ih =>
    exact step n i (weaken (n+1) i hi) (ih i (lower n i hi))
      fun j hj => ih j (neighbor n i j hi hj)

#print axioms twoHits
#print axioms survives
end CriticalPartnerRadius
