import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace RotatingPortLoads

theorem route_injective {r i j : ℕ} (lt : i < j)
    (range : j < i+r) : i%r ≠ j%r := by
  intro h
  have d := (Nat.modEq_iff_dvd' lt.le).mp h
  have a := Nat.le_of_dvd (show 0 < j-i by omega) d
  omega

theorem balanced (r h j : ℕ) (hj : j < r) :
    ((Finset.range (r*h)).filter fun i => i % r = j).card = h := by
  have pos : r > 0 := by omega
  have id : ∀ t, j + r*t < r*h ↔ t < h := by
    intro t
    constructor
    · intro lt
      by_contra! he
      have := Nat.mul_le_mul_left r he
      omega
    · intro lt
      have e := Nat.mul_le_mul_left r (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at e
      omega
  have eq : ((Finset.range (r*h)).filter fun i => i % r = j) =
      (Finset.range h).image (fun t => j + r*t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨a,b⟩
      have e := Nat.mod_add_div i r
      rw [b] at e
      exact ⟨i/r,(id _).mp (by rwa [e]),e⟩
    · rintro ⟨t,lt,rfl⟩
      exact ⟨(id t).mpr lt, by simp [Nat.mod_eq_of_lt hj]⟩
  rw [eq, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel hab)

theorem external_count {q x y l r h a : ℕ}
    (balance : 3*q = 3*x + l)
    (right : r = q + y) (left : r = x + l + h)
    (cover : y = h + 2*a) : 3*a = l ∧ x+a = q := by omega

#print axioms route_injective
#print axioms balanced
#print axioms external_count

end RotatingPortLoads
