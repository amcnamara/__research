import Std

/-! Each slot is a spare or an ordered pair. The bits on a pair say
which of two specified demand sets receive its labels. -/
namespace SharedSlotCapacity

inductive Hit where
  | spare
  | pair (left right : Bool)

structure Entry where
  chosen : Hit
  both : Bool
  allowed : chosen = .pair true true → both = true

def count : Hit → Nat
  | .spare => 1
  | .pair l r => l.toNat + r.toNat

def used (s : Entry) := count s.chosen
def extra (s : Entry) := s.both.toNat

theorem local_bound (x : Entry) : used x ≤ 1 + extra x := by
  obtain ⟨c,b,g⟩ := x
  cases c with
  | spare => exact Nat.le_add_right _ _
  | pair l r =>
    cases l <;> cases r <;> cases b <;> simp_all [used, extra, count]

theorem global_bound (S : List Entry) :
    (S.map used).sum ≤ S.length + (S.map extra).sum := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons s S ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := local_bound s
    omega

theorem no_tuple (S : List Entry) (a b c : Nat)
    (oddHits : a+b+c ≤ (S.map used).sum)
    (cut : S.length + (S.map extra).sum < a+b+c) : False :=
  (Nat.not_lt_of_ge (Nat.le_trans oddHits (global_bound S))) cut

/-- The spare list can absorb any even surplus. -/
theorem fill (m minimum spares : Nat) (fit : minimum + spares ≤ m)
    (par : (minimum + spares) % 2 = m % 2) :
    ∃ p : Nat, minimum + spares + 2*p = m := by
  exact ⟨(m-(minimum+spares))/2, by omega⟩

#print axioms local_bound
#print axioms global_bound
#print axioms no_tuple
#print axioms fill
end SharedSlotCapacity
