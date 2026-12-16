import DirectionalPermissionRanks
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! Select one translated permission vector and keep every rival assignment
out of its section. The small-excess argument here counts all possible rivals.
It does not formalize the efficient filling algorithm. -/

open Finset Module
namespace PermissionSection
noncomputable section
variable {I Y : Type} [Fintype I] [DecidableEq I]

theorem low_spill (V : Space I) (S : Finset I) {k : ℕ} (hk : k ≤ dim V) :
    ∃ U ≤ V, dim U = k ∧ seen U S ≤ seen V S - (dim V - k) := by
  let g := dim V - k
  have eq := seen_add V S
  by_cases h : g ≤ seen V S
  · obtain ⟨B, bs, ib, sb⟩ := basis V S
    obtain ⟨G, gb, sg⟩ := exists_subset_card_eq (show g ≤ #B by omega)
    have cg := seen_add V G
    rw [seen_indep gb ib, sg] at cg
    have idem : V ⊓ van G ⊓ van S = V ⊓ van S := by
      rw [inf_assoc, inf_eq_right.mpr (van_anti (gb.trans bs))]
    have c := seen_add (V ⊓ van G) S
    rw [idem] at c
    unfold g at *
    exact ⟨V ⊓ van G, inf_le_left, by omega, by omega⟩
  · obtain ⟨U, le, d⟩ := trim (V ⊓ van S) (k := k) (by unfold g at h; omega)
    exact ⟨U, le.trans inf_le_left, d, by
      rw [seen, inf_eq_left.mpr (le.trans inf_le_right), Nat.sub_self]
      exact Nat.zero_le _⟩

/-- Number of free bits after allowing U on the specified signs S
and arbitrary changes elsewhere. -/
theorem bad_bound (U : Space I) {S T : Finset I} (h : S ⊆ T) :
    dim (U ⊔ van S) + #S ≤ Fintype.card I + seen U T := by
  have d : dim (van S) ≤ Fintype.card I - #S := by
    have s := seen_le (van S) Sᶜ
    rw [seen, ← van_union, union_compl, van_univ, dim_bot, Nat.sub_zero, card_compl] at s
    exact s
  have c := card_le_univ S
  have m := seen_mono U h
  have a := seen_add U S
  have e : dim (U ⊔ van S) + dim (U ⊓ van S) = dim U + dim (van S) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  omega

def works (T : Y → Finset I) (x : I → K) (y : Y) := ∀ i ∈ T y, x i = 1

def uniqueOn (T : Y → Finset I) (x : I → K) (U : Space I) (y : Y) : Prop :=
  ∀ u ∈ U, ∀ z, works T (x + u) z ↔ u = 0 ∧ z = y

omit [DecidableEq I] [Fintype I] in
theorem isolate (T : Y → Finset I) (x : I → K) (U : Space I) (y : Y)
    (active : works T x y) (inj : U ⊓ van (T y) = ⊥)
    (avoid : ∀ u ∈ U, ∀ z, z ≠ y → ¬ works T (x + u) z) :
    uniqueOn T x U y := by
  intro u hu z
  constructor
  · intro ok
    have e : z = y := by_contradiction fun ne => avoid u hu z ne ok
    refine ⟨?_, e⟩
    have p : u ∈ U ⊓ van (T y) := by
      refine ⟨hu, ?_⟩
      intro i hi
      subst z
      have := ok i hi
      simpa [active i hi] using this
    rwa [inj, Submodule.mem_bot] at p
  · rintro ⟨rfl, rfl⟩
    simpa using active

omit [Fintype I] [DecidableEq I] in
theorem kills (V : Space I) (T : Finset I)
    (inj : V ⊓ van T = ⊥) {U : Space I} (le : U ≤ V) :
    U ⊓ van T = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf_right _ le).trans inj.le)

theorem guarded (T : Y → Finset I) (V : Space I) (y : Y) {k : ℕ}
    (inj : V ⊓ van (T y) = ⊥) (G : Finset I)
    (cap : k + #G ≤ dim V) (off : G ⊆ (T y)ᶜ)
    (hit : ∀ z, z ≠ y → ∃ i ∈ G, i ∈ T z) :
    ∃ U ≤ V, dim U = k ∧ ∃ x, uniqueOn T x U y := by
  have := seen_le V G
  have := seen_add V G
  obtain ⟨U, h, d⟩ := trim (V ⊓ van G) (k := k) (by omega)
  let x := fun i => if i ∈ T y then (1 : K) else 0
  refine ⟨U, h.trans inf_le_left, d, x,
    isolate T x U y (fun i hi => if_pos hi)
      (kills V _ inj (h.trans inf_le_left)) ?_⟩
  intro u hu z ne ok
  obtain ⟨i, ig, iz⟩ := hit z ne
  have t := ok i iz
  simp [x, mem_compl.mp (off ig), (h hu).2 i ig] at t

section
variable [Fintype Y] [DecidableEq Y]

/-- A bad rival fixes more fresh signs than the dimension available in U
plus the base-two logarithm of the number of possible rivals. -/
theorem avoid_all (T : Y → Finset I) (U : Space I) (y : Y) {v : ℕ}
    (inj : U ⊓ van (T y) = ⊥)
    (size : Fintype.card Y = 2 ^ v)
    (gap : ∀ z, z ≠ y → seen U (T y)ᶜ + v ≤ #(T z \ T y)) :
    ∃ x, uniqueOn T x U y := by
  classical
  let n := Fintype.card I
  let B := fun z => U ⊔ van (T z \ T y)
  let bad := fun z => univ.filter fun x => x ∈ B z
  let R := univ.erase y
  have each (z : Y) (hz : z ∈ R) : #(bad z) * 2 ^ v ≤ 2 ^ n := by
    have dis : T z \ T y ⊆ (T y)ᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have eq : #(bad z) = 2 ^ dim (B z) := by
      unfold bad
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := K)]
      simp [K, dim]
    have h := bad_bound U dis
    have g := gap z (mem_erase.mp hz).1
    have le : dim (B z) + v ≤ n := by unfold B n; omega
    rw [eq, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) le
  have low : #(R.biUnion bad) < #(univ : Finset (I → K)) := by
    have r : #R < 2 ^ v := by
      rw [← size]
      exact card_lt_univ_of_not_mem (show y ∉ R by simp [R])
    rw [card_univ, Fintype.card_fun, ZMod.card]
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ v)
    calc
      _ ≤ (∑ z ∈ R, #(bad z)) * 2 ^ v := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _z ∈ R, 2 ^ n := by rw [sum_mul]; exact sum_le_sum each
      _ < _ := by
        rw [sum_const, smul_eq_mul, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left r (by positivity)
  obtain ⟨w, _, hw⟩ := exists_mem_not_mem_of_card_lt_card low
  let x := fun i => if i ∈ T y then (1 : K) else 1 - w i
  refine ⟨x, isolate T x U y (fun i hi => if_pos hi) inj ?_⟩
  intro u hu z ne ok
  apply hw
  refine mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨ne, mem_univ _⟩,
    mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  refine Submodule.mem_sup.mpr ⟨u, hu, w - u, ?_, by abel⟩
  intro i hi
  obtain ⟨iz, iy⟩ := mem_sdiff.mp hi
  have h : (1 : K) - w i + u i = 1 := by
    simpa [x, iy] using ok i iz
  rw [Pi.sub_apply]
  linear_combination -h

end

/-- Resolve both ranges of excess rank uniformly in the direction dimension. -/
theorem section_target [Fintype Y] [DecidableEq Y]
    (W : Space I) (T : Y → Finset I) (y : Y) {v : ℕ}
    (hv : 136 ≤ v) (size : Fintype.card Y = 2 ^ v)
    (sep : ∀ z, z ≠ y → (v - 1).choose 2 ≤ #(T z \ T y))
    (G : Finset I) (cost : #G ≤ 7 * ((v + 2) / 3)) (off : G ⊆ (T y)ᶜ)
    (hit : ∀ z, z ≠ y → ∃ i ∈ G, i ∈ T z)
    {k : ℕ} (have_rank : k ≤ seen W (T y))
    (room : seen W (T y) + seen W (T y)ᶜ + 28*k ≤
         dim W + 28*seen W (T y) + 28) :
    ∃ U ≤ W, dim U = k ∧ ∃ x, uniqueOn T x U y := by
  obtain ⟨V, vw, dv, inj, spill⟩ := lift W (T y)
  have enough : k ≤ dim V := by omega
  by_cases cap : k + #G ≤ dim V
  · obtain ⟨U, le, d, w⟩ := guarded T V y inj G cap off hit
    exact ⟨U, le.trans vw, d, w⟩
  obtain ⟨U, le, d, bound⟩ := low_spill V (T y)ᶜ enough
  refine ⟨U, le.trans vw, d, avoid_all T U y (kills V _ inj le) size ?_⟩
  intro z ne
  have small : seen U (T y)ᶜ ≤ 63 * (v + 2) + 1 := by omega
  have pairs : 64 * v + 127 ≤ (v - 1).choose 2 := by
    rw [Nat.choose_two_right]
    have h : 2 * (64 * v + 127) ≤ (v - 1) * (v - 1 - 1) := by
      have a : v - 1 + 1 = v := by omega
      have b : v - 1 - 1 + 2 = v := by omega
      nlinarith [Nat.mul_le_mul (show 135 ≤ v - 1 by omega)
        (show 134 ≤ v - 1 - 1 by omega)]
    omega
  exact le_trans (by omega) (sep z ne)

theorem section_of_ranks [Fintype Y] [DecidableEq Y]
    (W : Space I) (T : Y → Finset I) (y : Y) {v : ℕ}
    (hv : 136 ≤ v) (size : Fintype.card Y = 2 ^ v)
    (sep : ∀ z, z ≠ y → (v - 1).choose 2 ≤ #(T z \ T y))
    (G : Finset I) (cost : #G ≤ 7 * ((v + 2) / 3)) (off : G ⊆ (T y)ᶜ)
    (hit : ∀ z, z ≠ y → ∃ i ∈ G, i ∈ T z)
    (choice : 5 * dim W + 2 * seen W (T y)ᶜ ≤ 54 * seen W (T y)) :
    ∃ U ≤ W, dim U = (dim W + 7) / 8 ∧ ∃ x, uniqueOn T x U y := by
  have full := seen_subadd W (T y) (T y)ᶜ
  rw [union_compl, seen_univ] at full
  exact section_target W T y hv size sep G cost off hit (by omega) (by omega)

#print axioms section_of_ranks

end
end PermissionSection
