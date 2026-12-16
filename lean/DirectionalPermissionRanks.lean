import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The coordinates of a binary direction space can be exchanged to improve
their coverage outside one forbidden set. Rank means the number of independent
coordinate restrictions, expressed as the drop in dimension of the kernel. -/

open Finset Module
namespace PermissionSection
noncomputable section

abbrev K := ZMod 2
abbrev Space (I : Type) := Submodule K (I → K)
variable {I : Type} [Fintype I] [DecidableEq I]

def van (S : Finset I) : Space I where
  carrier := {x | ∀ i ∈ S, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem mem_van {x : I → K} {S : Finset I} :
    x ∈ van S ↔ ∀ i ∈ S, x i = 0 := Iff.rfl

omit [Fintype I] [DecidableEq I] in
theorem van_anti {S T : Finset I} (h : S ⊆ T) : van T ≤ van S :=
  fun _ hx i hi => hx i (h hi)

omit [Fintype I] in
@[simp] theorem van_union (S T : Finset I) : van (S ∪ T) = van S ⊓ van T := by
  ext x
  simp only [mem_van, Submodule.mem_inf, mem_union]
  constructor
  · exact fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩
  · rintro ⟨hl,hr⟩ i (hi|hi)
    · exact hl i hi
    · exact hr i hi

omit [Fintype I] [DecidableEq I] in
@[simp] theorem van_empty : van (∅ : Finset I) = ⊤ := by
  ext
  simp

omit [DecidableEq I] in
@[simp] theorem van_univ : van (univ : Finset I) = ⊥ := by
  ext x
  simp [funext_iff]

def dim (W : Space I) := finrank K W

omit [DecidableEq I] in
theorem dim_le {V W : Space I} (l : V ≤ W) : dim V ≤ dim W :=
  Submodule.finrank_mono l

def seen (W : Space I) (S : Finset I) := dim W - dim (W ⊓ van S)

omit [DecidableEq I] in
theorem seen_add (W : Space I) (S : Finset I) :
    seen W S + dim (W ⊓ van S) = dim W :=
  Nat.sub_add_cancel (dim_le inf_le_left)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem dim_bot : dim (⊥ : Space I) = 0 := finrank_bot _ _

omit [DecidableEq I] in
@[simp] theorem seen_univ (W : Space I) : seen W univ = dim W := by simp [seen]
omit [Fintype I] [DecidableEq I] in
@[simp] theorem seen_empty (W : Space I) : seen W ∅ = 0 := by simp [seen]

omit [DecidableEq I] in
theorem seen_mono (W : Space I) {S T : Finset I} (h : S ⊆ T) : seen W S ≤ seen W T :=
  Nat.sub_le_sub_left (dim_le (inf_le_inf_left W (van_anti h))) _

theorem seen_subadd (W : Space I) (S T : Finset I) :
    seen W (S ∪ T) ≤ seen W S + seen W T := by
  have eq : dim ((W ⊓ van S) ⊔ (W ⊓ van T)) + dim (W ⊓ van (S ∪ T)) =
      dim (W ⊓ van S) + dim (W ⊓ van T) := by
    rw [van_union, inf_inf_distrib_left]
    exact Submodule.finrank_sup_add_finrank_inf_eq _ _
  have := dim_le (show W ⊓ van S ⊔ W ⊓ van T ≤ W from sup_le inf_le_left inf_le_left)
  have := seen_add W (S ∪ T)
  have := seen_add W S
  have := seen_add W T
  omega

omit [DecidableEq I] in
theorem seen_one (W : Space I) (i : I) : seen W {i} ≤ 1 := by
  let p : (I → K) →ₗ[K] K := LinearMap.proj i
  have ek : LinearMap.ker p = van {i} := by
    ext x
    simp [LinearMap.mem_ker, p]
  have f := (p.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, ← W.finrank_map_subtype_eq, ek,
    Submodule.map_comap_subtype] at f
  have b := (p.domRestrict W).range.finrank_le
  rw [Module.finrank_self] at b
  unfold seen dim
  omega

theorem seen_le (W : Space I) (S : Finset I) : seen W S ≤ #S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi, show insert i S = {i} ∪ S by ext; simp]
    exact (seen_subadd _ _ _).trans (by have := seen_one W i; omega)

theorem seen_indep {W : Space I} {S T : Finset I} (h : S ⊆ T)
    (eq : seen W T = #T) : seen W S = #S := by
  have hu := seen_subadd W S (T \ S)
  rw [union_sdiff_of_subset h] at hu
  have sub := card_sdiff_add_card_inter T S
  rw [inter_eq_right.mpr h] at sub
  have := seen_le W S
  have := seen_le W (T \ S)
  omega

theorem extend {W : Space I} {S T : Finset I} (h : S ⊆ T)
    (eq : seen W S = #S) :
    ∃ B, S ⊆ B ∧ B ⊆ T ∧ seen W B = #B ∧ #B = seen W T := by
  let choices := T.powerset.filter fun B => S ⊆ B ∧ seen W B = #B
  obtain ⟨B, hb, mx⟩ := exists_max_image choices card
    ⟨S, by simp [choices, h, eq]⟩
  obtain ⟨bt, sb, idb⟩ := show B ⊆ T ∧ S ⊆ B ∧ seen W B = #B by
    simpa [choices] using hb
  refine ⟨B, sb, bt, idb, ?_⟩
  have same : W ⊓ van T = W ⊓ van B := by
    apply le_antisymm (inf_le_inf_left W (van_anti bt))
    intro w hw
    refine ⟨hw.1, ?_⟩
    intro i hi
    by_contra bad
    have ni : i ∉ B := fun mem => bad (hw.2 i mem)
    have loss : W ⊓ van (insert i B) < W ⊓ van B := by
      refine lt_of_le_not_le (inf_le_inf_left W (van_anti (subset_insert ..))) ?_
      exact fun ge => bad ((ge hw).2 i (mem_insert_self ..))
    have drop : dim (W ⊓ van (insert i B)) < dim (W ⊓ van B) :=
      Submodule.finrank_lt_finrank_of_lt loss
    have ci := card_insert_of_not_mem ni
    have inc : seen W (insert i B) = #(insert i B) := by
      have := seen_le W (insert i B)
      have := seen_add W (insert i B)
      have := seen_add W B
      omega
    have := mx (insert i B) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hi bt), sb.trans (subset_insert ..), inc⟩)
    omega
  rw [← idb, seen, seen, same]

theorem basis (W : Space I) (S : Finset I) :
    ∃ B ⊆ S, seen W B = #B ∧ #B = seen W S := by
  obtain ⟨B, _, bs, e⟩ := extend (W := W) (empty_subset S) (by simp)
  exact ⟨B, bs, e⟩

theorem trim (W : Space I) {k : ℕ} (hk : k ≤ dim W) :
    ∃ U ≤ W, dim U = k := by
  obtain ⟨B, _, ind, sz⟩ := basis W univ
  rw [seen_univ] at sz
  obtain ⟨S, sb, sc⟩ := exists_subset_card_eq (show dim W - k ≤ #B by omega)
  refine ⟨W ⊓ van S, inf_le_left, ?_⟩
  have := seen_add W S
  have := seen_indep sb ind
  omega

theorem exchange {W : Space I} {B : Finset I}
    (ind : seen W B = #B) (sz : #B = dim W) (T : Finset I) :
    ∃ C, seen W C = #C ∧ #C = #B ∧ B \ C ⊆ T ∧ C \ B ⊆ Tᶜ ∧
      #(C \ B) + #(B \ T) = seen W Tᶜ := by
  have sub : B \ T ⊆ Tᶜ := fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  obtain ⟨J, bj, jt, ij, sj⟩ := extend sub (seen_indep sdiff_subset ind)
  obtain ⟨C, jc, cb, ic, sc⟩ := extend (subset_union_left (s₂ := B)) ij
  have fill : seen W (J ∪ B) = #B := by
    have := seen_mono W (show B ⊆ J ∪ B from subset_union_right)
    have := seen_add W (J ∪ B)
    omega
  have sub1 : B \ C ⊆ T := by
    intro i h
    obtain ⟨ib, nc⟩ := mem_sdiff.mp h
    exact by_contradiction fun nt => nc (jc (bj (mem_sdiff.mpr ⟨ib, nt⟩)))
  have sub2 : C \ B ⊆ Tᶜ := by
    intro i h
    obtain ⟨ic', nb⟩ := mem_sdiff.mp h
    exact jt ((mem_union.mp (cb ic')).resolve_right nb)
  have dec : J = (C \ B) ∪ (B \ T) := by
    ext i
    constructor
    · intro hij
      by_cases ib : i ∈ B
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨ib, mem_compl.mp (jt hij)⟩))
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨jc hij, ib⟩))
    · intro hi
      rcases mem_union.mp hi with ib|ib
      · exact (mem_union.mp (cb (mem_sdiff.mp ib).1)).resolve_right (mem_sdiff.mp ib).2
      · exact bj ib
  have dis : Disjoint (C \ B) (B \ T) := disjoint_left.mpr
    fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  refine ⟨C, ic, sc.trans fill, sub1, sub2, ?_⟩
  rw [← sj, dec, card_union_of_disjoint dis]

/-- A complement on which the chosen projection is injective,
with the smallest possible rank on the other coordinates. -/
theorem lift (W : Space I) (T : Finset I) :
    ∃ V ≤ W, dim V = seen W T ∧ V ⊓ van T = ⊥ ∧
        seen V Tᶜ + dim W = seen W T + seen W Tᶜ := by
  obtain ⟨B, bt, ib, sb⟩ := basis W T
  obtain ⟨C, bc, _, ic, sc⟩ := extend (subset_univ B) ib
  rw [seen_univ] at sc
  let S := C \ B
  have st : S ⊆ Tᶜ := by
    intro i hi
    obtain ⟨ci, nb⟩ := mem_sdiff.mp hi
    refine mem_compl.mpr fun ti => ?_
    have le := seen_mono W (insert_subset ti bt)
    rw [seen_indep (insert_subset ci bc) ic, card_insert_of_not_mem nb] at le
    omega
  have d : dim (W ⊓ van S) = seen W T := by
    have a := seen_add W S
    rw [seen_indep (show S ⊆ C from sdiff_subset) ic] at a
    have t := card_sdiff_add_card_inter C B
    rw [inter_eq_right.mpr bc] at t
    change #(C \ B) + _ = _ at a
    omega
  refine ⟨W ⊓ van S, inf_le_left, d, ?_, ?_⟩
  · have lc := seen_mono W (show C ⊆ S ∪ T by
      intro i hi
      by_cases mem : i ∈ B
      · exact mem_union.mpr (.inr (bt mem))
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi, mem⟩)))
    rw [inf_assoc, ← van_union]
    symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    change dim (W ⊓ van (S ∪ T)) ≤ dim (⊥ : Space I)
    rw [dim_bot]
    have := seen_add W (S ∪ T)
    omega
  · have a := seen_add (W ⊓ van S) Tᶜ
    rw [inf_assoc, inf_eq_right.mpr (van_anti st)] at a
    have := seen_add W Tᶜ
    omega

section Counts
variable {Y Z : Type} [Fintype Y] [Fintype Z]

def visits (T : Y → Finset I) (i : I) := #{y | i ∈ T y}

omit [Fintype I] in
theorem visits_total (T : Y → Finset I) (B : Finset I) :
    ∑ y, #(B ∩ T y) = ∑ i ∈ B, visits T i := by
  have aux (i : I) : visits T i = ∑ y, if i ∈ T y then (1:ℕ) else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  simp_rw [aux]
  rw [sum_comm (s := B)]
  apply sum_congr rfl
  intro y _
  rw [sum_boole, Nat.cast_id, show B ∩ T y = B.filter (· ∈ T y) by ext; simp]

theorem exchange_count (W : Space I) (T : Finset I) (L : Z → Finset I)
    (low : ∀ i ∈ T, 27 * visits L i = Fintype.card Z)
    (high : ∀ i ∈ Tᶜ, 2 * Fintype.card Z ≤ 27 * visits L i)
    {B : Finset I} (ind : seen W B = #B) (sz : #B = dim W) :
    27 * (∑ z, #(B ∩ L z)) + Fintype.card Z * (seen W Tᶜ + #(B ∩ T)) ≤
      27 * (∑ z, seen W (L z)) + Fintype.card Z * dim W := by
  obtain ⟨C, ic, sc, hl, hr, size⟩ := exchange ind sz T
  have weights : 27 * (∑ z, #(B ∩ L z)) + Fintype.card Z * #(C \ B) ≤
      27 * (∑ z, #(C ∩ L z)) := by
    have bl : ∑ i ∈ B \ C, 27 * visits L i = #(B \ C) * Fintype.card Z :=
      sum_const_nat fun i h => low i (hl h)
    have cr : #(C \ B) * (2 * Fintype.card Z) ≤ ∑ i ∈ C \ B, 27 * visits L i := by
      rw [← sum_const_nat (s := C \ B) (f := fun _ => 2 * Fintype.card Z) (fun _ _ => rfl)]
      exact sum_le_sum fun i h => high i (hr h)
    have count : #(B \ C) = #(C \ B) := by
      have := card_sdiff_add_card_inter B C
      have eq := card_sdiff_add_card_inter C B
      rw [inter_comm] at eq
      omega
    rw [count] at bl
    have bc := sum_inter_add_sum_diff B C (fun i => 27 * visits L i)
    have cb := sum_inter_add_sum_diff C B (fun i => 27 * visits L i)
    rw [inter_comm] at cb
    rw [visits_total, visits_total, mul_sum, mul_sum]
    linarith only [bl, cr, bc, cb]
  have up : ∑ z, #(C ∩ L z) ≤ ∑ z, seen W (L z) := by
    apply sum_le_sum
    intro z _
    rw [← seen_indep inter_subset_left ic]
    exact seen_mono W inter_subset_right
  have eq : seen W Tᶜ + #(B ∩ T) = #(C \ B) + dim W := by
    have := card_sdiff_add_card_inter B T
    omega
  rw [eq, mul_add]
  linarith only [weights, up]

omit [Fintype I] [DecidableEq I] in
theorem preserving (D : Z → Y → Y) (perm : ∀ z, Function.Bijective (D z)) (p : Y → ℕ) :
    ∑ y, ∑ z, p (D z y) = Fintype.card Z * ∑ y, p y := by
  rw [sum_comm]
  simpa only [card_univ] using sum_const_nat (s := univ)
    (f := fun z => ∑ y, p (D z y)) (m := ∑ y, p y)
    (fun z _ => Fintype.sum_bijective (D z) (perm z) _ _ (fun _ => rfl))

/-- T chooses each label a fraction 1/8 of the time. For each fixed
noise seed D permutes the assignments. Over the seeds old labels survive
with probability 1/27 and every other label appears at least twice as often. -/
theorem rank_mean [Nonempty Z]
    (W : Space I) (T : Y → Finset I) (D : Z → Y → Y)
    (perm : ∀ z, Function.Bijective (D z))
    (uniform : ∀ i, 8 * visits T i = Fintype.card Y)
    (low : ∀ y i, i ∈ T y → 27 * visits (fun z => T (D z y)) i = Fintype.card Z)
    (high : ∀ y i, i ∈ (T y)ᶜ → 2 * Fintype.card Z ≤ 27 * visits (fun z => T (D z y)) i) :
    (∑ y, (5 * dim W + 2 * seen W (T y)ᶜ)) ≤ ∑ y, 54 * seen W (T y) := by
  obtain ⟨B, _, ind, sz⟩ := basis W univ
  rw [seen_univ] at sz
  have h := sum_le_sum (s := univ) fun y _ =>
    exchange_count W (T y) (fun z => T (D z y)) (low y) (high y) ind sz
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at h
  rw [preserving D perm (fun y => #(B ∩ T y)), preserving D perm (fun y => seen W (T y))] at h
  have bound : 27 * (∑ y, #(B ∩ T y)) + (∑ y, seen W (T y)ᶜ) + (∑ y, #(B ∩ T y)) ≤
      27 * (∑ y, seen W (T y)) + Fintype.card Y * dim W := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Z))
    linarith only [h]
  have count : 8 * (∑ y, #(B ∩ T y)) = Fintype.card Y * dim W := by
    rw [visits_total, mul_sum, sum_const_nat (fun i _ => uniform i), sz, mul_comm]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  linarith only [bound, count]

theorem rank_choice [Nonempty Y] [Nonempty Z]
    (W : Space I) (T : Y → Finset I) (D : Z → Y → Y)
    (perm : ∀ z, Function.Bijective (D z))
    (uniform : ∀ i, 8 * visits T i = Fintype.card Y)
    (low : ∀ y i, i ∈ T y → 27 * visits (fun z => T (D z y)) i = Fintype.card Z)
    (high : ∀ y i, i ∈ (T y)ᶜ → 2 * Fintype.card Z ≤ 27 * visits (fun z => T (D z y)) i) :
    ∃ y, 5 * dim W + 2 * seen W (T y)ᶜ ≤ 54 * seen W (T y) := by
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun y _ => bad y)
  exact Nat.not_lt_of_le (rank_mean W T D perm uniform low high) lt

end Counts

#print axioms PermissionSection.rank_choice
#print axioms PermissionSection.lift

end
end PermissionSection
