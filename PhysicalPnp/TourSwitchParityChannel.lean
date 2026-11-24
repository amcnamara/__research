import PhysicalPnp.TourSwitchThree

/-! Exact classical one-way communication after layer coordinates are known.
A prefix may be discarded once its parity is read. Two prefixes of identical
length force distinct messages when the suffix is held fixed. -/
namespace PhysicalPnp.TourSwitchParityChannel

open Equiv Equiv.Perm TourSwitchLayers TourSwitchThree

/-- On three lanes the three odd permutations each swap two entries. -/
def odd (p : Local) : Bool :=
  (p 0 == 0 && p 1 != 1) || (p 0 != 0 && p 1 == 1) || (p 0 != 0 && p 2 == 2)

private theorem finite_rule : (∀ p : Local, odd p = false ↔ sign p = 1) ∧
    (∀ p q : Local, odd (p*q) = (odd p ^^ odd q)) := by decide +kernel

/-- A left-to-right reader holding a single parity bit. -/
def read : Bool → List Local → Bool
  | b, [] => b
  | b, p::ps => read (b ^^ odd p) ps

theorem read_value (b : Bool) (ps : List Local) : read b ps = (b ^^ odd (runList ps)) := by
  induction ps generalizing b with
  | nil => cases b <;> decide
  | cons p ps ih =>
    rw [read,ih,runList,finite_rule.2]
    generalize odd p = a
    generalize odd (runList ps) = c
    cases b <;> cases a <;> cases c <;> decide

theorem read_append (b : Bool) (u v : List Local) : read b (u++v) = read (read b u) v := by
  induction u generalizing b with
  | nil => rfl
  | cons p ps ih => exact ih (b ^^ odd p)

theorem decide_tour (f : Fin (m+1) → Local) : read false (List.ofFn f)=false ↔ Tour f := by
  rw [read_value, ←lap_list,tour_iff_sign]
  simpa only [Bool.false_xor] using finite_rule.1 (lap f)

def zeros (n : ℕ) : List Local := List.replicate n 1
def twisted (k : ℕ) : List Local := Equiv.swap 0 1 :: zeros k

theorem read_zeros (b : Bool) (n : ℕ) : read b (zeros n)=b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,read]
    change read (b ^^ false) (zeros n) = b
    rw [ih,Bool.xor_false]

theorem read_twisted (k : ℕ) : read false (twisted k)=true := read_zeros _ _

/-- A receiver that has to answer the layered decision at this fixed cut
must distinguish two prefixes, even when the suffix has fixed positive length. -/
theorem messages_differ {S : Type*} (k tail : ℕ) (send : List Local → S)
    (finish : S → List Local → Bool)
    (correct : ∀ u v : List Local, u.length=k+1 → v.length=tail →
      finish (send u) v=read false (u++v)) : send (zeros (k+1)) ≠ send (twisted k) := by
  intro same
  have a := correct (zeros (k+1)) (zeros tail) (by simp [zeros]) (by simp [zeros])
  have b := correct (twisted k) (zeros tail) (by simp [twisted,zeros]) (by simp [zeros])
  rw [same] at a
  have collision := a.symm.trans b
  simp only [read_append, read_zeros, read_twisted] at collision
  cases collision

end PhysicalPnp.TourSwitchParityChannel
