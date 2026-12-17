import OldAddressProjection
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Pair projections of a local extension and specialization of its scalar
expectations. Characteristic two is allowed. The three nonzero samples
may lie in an extension field.
-/

namespace EveryQuadraticOnTheAddressGroups

open Finset OldAddressProjection

theorem leaf {V E : Type} [DecidableEq V] (touched : Finset V)
    (H : Finset E) (sites : E → Finset V) (used : Finset V)
    (small : touched.card ≤ 2) (live : 0 < H.card)
    (ternary : ∀ e ∈ H, (sites e).card = 3)
    (range : ∀ e ∈ H, sites e ⊆ used)
    (cover : ∀ v ∈ used, ∃ e ∈ H, v ∈ sites e)
    (growth : 7 * H.card < 4 * used.card)
    (pair : H.card = 2 → 5 ≤ used.card) :
    ∃ v ∈ used, v ∉ touched ∧ (H.filter (fun e => v ∈ sites e)).card = 1 := by
  classical
  by_contra nope
  have low (v : V) (hv : v ∈ used) :
      2 ≤ (∑ e ∈ H, if v ∈ sites e then 1 else (0 : ℕ)) +
      (if v ∈ touched then 1 else 0) := by
    obtain ⟨e, he, hev⟩ := cover v hv
    have pos : 0 < (H.filter (fun i => v ∈ sites i)).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he,hev⟩⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    split
    · omega
    · rename_i away
      have ne : (H.filter (fun i => v ∈ sites i)).card ≠ 1 :=
        fun eq => nope ⟨v,hv,away,eq⟩
      omega
  have high (e : E) (he : e ∈ H) :
      (∑ v ∈ used, if v ∈ sites e then 1 else (0 : ℕ)) ≤ 3 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, ← ternary e he]
    exact card_le_card fun v hv => (mem_filter.mp hv).2
  have q := sum_le_sum low
  rw [sum_add_distrib, sum_comm (s := used) (t := H), ← sum_filter] at q
  have h := sum_le_sum high
  have a : (used.filter (· ∈ touched)).card ≤ touched.card :=
    card_le_card fun v hv => (mem_filter.mp hv).2
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at q h
  have one : H.card = 1 → 3 ≤ used.card := by
    intro _
    obtain ⟨e, he⟩ := card_pos.mp live
    rw [← ternary e he]
    exact card_le_card (range e he)
  by_cases three : H.card = 3 <;> omega

variable {K : Type} [Field K]

/-- One summand per assignment to each pair of groups occurring in a
    quadratic. Linear or constant terms use a factor equal to one. -/
theorem change {J : Type} [Fintype J] (t : K)
    (c x y a b : J → K) :
    (∑ i, c i * (x i + t * a i) * (y i + t * b i)) =
      (∑ i, c i * x i * y i) +
      t * (∑ i, (c i * x i * b i + c i * a i * y i)) +
      t^2 * ∑ i, c i * a i * b i := by
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem vanish (b a c t u v : K) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (t0 : b + t * a + t^2 * c = 0)
    (u0 : b + u * a + u^2 * c = 0)
    (v0 : b + v * a + v^2 * c = 0) : b = 0 := by
  have lin (r s : K) (rs : r ≠ s) (r0 : b + r * a + r^2 * c = 0)
      (s0 : b + s * a + s^2 * c = 0) : a + (r+s)*c = 0 := by
    apply (mul_eq_zero.mp (show (r-s)*(a+(r+s)*c) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr rs)
    calc
      _ = b + r*a + r^2*c - (b + s*a + s^2*c) := by ring
      _ = 0 := by rw [r0, s0, sub_self]
  have eq : (u-v)*c = 0 := by
    calc
      _ = a + (t+u)*c - (a + (t+v)*c) := by ring
      _ = 0 := by rw [lin t u tu t0 u0, lin t v tv t0 v0, sub_self]
  have hc := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr uv)
  have ha : a = 0 := by simpa [hc] using lin t u tu t0 u0
  simpa [hc, ha] using t0

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem slice {S : Space K X} {T : Space K Y} {f : X → Y → K}
    (row : Orthogonal S T f) (x : X)
    {L : Type} [Field L] [DecidableEq L] (embed : K →+* L)
    (tests : ∀ q, Kills T q → (fun i => ∑ y, q y * f i y) ∈ S.lines →
      ∃ a c t u v : L, t ≠ u ∧ t ≠ v ∧ u ≠ v ∧
      ∀ w ∈ ({t,u,v} : Finset L),
      embed (∑ y, q y * f x y) + w * a + w^2 * c = 0) :
    (fun y => f x y) ∈ T.lines := by
  apply detect
  intro q hq
  obtain ⟨a,c,t,u,v,tu,tv,uv,test⟩ := tests q hq (detect (fun p hp => row p q hp hq))
  apply embed.injective
  rw [map_zero]
  exact vanish _ a c t u v tu tv uv (test t (by simp)) (test u (by simp)) (test v (by simp))

#print axioms leaf
#print axioms change
#print axioms vanish
#print axioms slice

end EveryQuadraticOnTheAddressGroups
