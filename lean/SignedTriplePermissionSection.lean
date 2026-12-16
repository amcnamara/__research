import OneSurvivingPermissionVector
import Mathlib.Data.Fintype.Sigma

/-! The binary permission catalogue has one coordinate for each triple
of distinct variables and each local pattern on that triple. A coordinate
set to one disables the clause falsified by the pattern. -/

open Finset Module
namespace PermissionSection
noncomputable section
variable {A : Type} [Fintype A]

abbrev Triple (A : Type) [Fintype A] := ↥(powersetCard 3 (univ : Finset A))
abbrev Clause (A : Type) [Fintype A] := Σ s : Triple A, (↥s.val → Bool)

theorem three (s : Triple A) : #s.val = 3 := (mem_powersetCard.mp s.property).2

variable [DecidableEq A]

theorem eight (s : Triple A) : Fintype.card (↥s.val → Bool) = 8 := by
  simp [Fintype.card_fun, Fintype.card_coe, three s]

theorem label_count (A : Type) [Fintype A] [DecidableEq A] :
    Fintype.card (Clause A) = 8 * (Fintype.card A).choose 3 := by
  rw [Fintype.card_sigma]
  simp only [eight, sum_const, card_univ, smul_eq_mul]
  rw [mul_comm]
  simp [Triple, Fintype.card_coe, card_powersetCard]

def signAt (y : A → Bool) (s : Triple A) : Clause A := ⟨s, fun i => y i⟩
def required (y : A → Bool) : Finset (Clause A) := univ.image (signAt y)

theorem belongs (y : A → Bool) (s : Triple A) (p : ↥s.val → Bool) :
    Sigma.mk s p ∈ required y ↔ ∀ i : ↥s.val, y i = p i := by
  constructor
  · intro h
    obtain ⟨t, _, eq⟩ := mem_image.mp h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj eq
    exact congrFun (eq_of_heq he)
  · intro h
    exact mem_image.mpr ⟨s, mem_univ _, congrArg (Sigma.mk s) (funext h)⟩

/-- Multiply by the size of the three random-coordinate alphabets.
All other coordinates cancel on the two sides. -/
theorem visit_product {B : Type} [Fintype B]
    (f : A → B → Bool) (s : Triple A) (p : ↥s.val → Bool) :
    (Fintype.card B)^3 * visits (fun y : A → B => required (fun i => f i (y i))) ⟨s,p⟩ =
      Fintype.card (A → B) * ∏ i : ↥s.val, #{b | f i b = p i} := by
  let choices (i : A) := if h : i ∈ s.val then
    univ.filter (fun b => f i b = p ⟨i,h⟩) else univ
  have eq : univ.filter (fun y : A → B =>
      Sigma.mk s p ∈ required (fun i => f i (y i))) = Fintype.piFinset choices := by
    ext y
    simp only [mem_filter, mem_univ, true_and, belongs, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ s.val
      · simpa [choices, hi] using h ⟨i,hi⟩
      · simp [choices, hi]
    · intro h i
      simpa [choices, i.property] using h i
  have cancel : (∏ i ∈ (s.val)ᶜ, #(choices i)) = ∏ _i ∈ (s.val)ᶜ, Fintype.card B := by
    apply prod_congr rfl
    intro i hi
    simp [choices, mem_compl.mp hi]
  have local_count : (∏ i ∈ s.val, #(choices i)) = ∏ i : ↥s.val, #{b | f i b = p i} := by
    rw [← prod_attach]
    apply prod_congr rfl
    intro i _
    simp [choices, i.property]
  have all_count : Fintype.card (A → B) =
      (Fintype.card B)^3 * ∏ _i ∈ (s.val)ᶜ, Fintype.card B := by
    have e : (Fintype.card B)^3 = ∏ _i ∈ s.val, Fintype.card B := by rw [prod_const, three]
    rw [e, prod_mul_prod_compl, prod_const, card_univ, Fintype.card_fun]
  rw [visits, eq, Fintype.card_piFinset, ← prod_mul_prod_compl s.val,
    local_count, cancel, all_count]
  ac_rfl

theorem uniform_count (i : Clause A) : 8 * visits required i = Fintype.card (A → Bool) := by
  obtain ⟨s,p⟩ := i
  have h := visit_product (fun _ (b : Bool) => b) s p
  have ones : ∀ a : Bool, #{b | b = a} = 1 := by decide
  simpa only [ones, prod_const_one, mul_one, Fintype.card_bool] using h

def flipBit (a : Bool) (u : Fin 3) : Bool := if u = 0 then a else !a
def disturb (z : A → Fin 3) (y : A → Bool) : A → Bool := fun i => flipBit (y i) (z i)

omit [Fintype A] [DecidableEq A] in
theorem flip_perm (z : A → Fin 3) : Function.Bijective (disturb z) := by
  apply Function.Involutive.bijective
  intro y
  funext i
  by_cases h : z i = 0 <;> simp [disturb, flipBit, h]

theorem noisy (y : A → Bool) (s : Triple A) (p : ↥s.val → Bool) :
    27 * visits (fun z => required (disturb z y)) ⟨s,p⟩ =
      Fintype.card (A → Fin 3) * ∏ i : ↥s.val, if y i = p i then 1 else 2 := by
  have count : ∀ a b, #{u | flipBit a u = b} = if a = b then 1 else 2 := by decide
  simpa only [Fintype.card_fin, count] using visit_product (fun i => flipBit (y i)) s p

theorem off_count (y : A → Bool) (i : Clause A) (off : i ∈ (required y)ᶜ) :
    2 * Fintype.card (A → Fin 3) ≤ 27 * visits (fun z => required (disturb z y)) i := by
  obtain ⟨s,p⟩ := i
  simp only [mem_compl, belongs] at off
  obtain ⟨j, ne⟩ := not_forall.mp off
  rw [noisy, mul_comm 2]
  apply Nat.mul_le_mul_left
  let f := fun i : ↥s.val => if y i = p i then 1 else 2
  have nz : ∏ i ∈ univ.erase j, f i ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro i _
    unfold f
    split <;> decide
  rw [← mul_prod_erase univ f (mem_univ j), show f j = 2 from if_neg ne]
  omega

theorem rank_at_assignment (W : Space (Clause A)) :
    ∃ y, 5 * dim W + 2 * seen W (required y)ᶜ ≤ 54 * seen W (required y) := by
  refine rank_choice W required disturb flip_perm uniform_count ?_ off_count
  rintro y ⟨s,p⟩ h
  rw [noisy]
  simp [(belongs y s p).mp h]

theorem unequal {y z : A → Bool} {s : Triple A} {i : A}
    (mi : i ∈ s.val) (ne : y i ≠ z i) : signAt z s ∈ required z \ required y := by
  apply mem_sdiff.mpr
  refine ⟨mem_image.mpr ⟨s, mem_univ _, rfl⟩, fun h => ne ?_⟩
  exact (belongs y s (fun a => z a)).mp h ⟨i,mi⟩

theorem separation (y z : A → Bool) (ne : z ≠ y) :
    (Fintype.card A - 1).choose 2 ≤ #(required z \ required y) := by
  obtain ⟨i,diff⟩ := Function.ne_iff.mp (Ne.symm ne)
  let L := powersetCard 2 (univ.erase i)
  have out (p : ↥L) : i ∉ p.val := fun h =>
    not_mem_erase i _ ((mem_powersetCard.mp p.property).1 h)
  let extendPair (p : ↥L) : Triple A := ⟨insert i p.val, mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_insert_of_not_mem (out p), (mem_powersetCard.mp p.property).2]⟩⟩
  let f := fun p => signAt z (extendPair p)
  have inj : Function.Injective f := by
    intro a b eq
    have same : insert i a.val = insert i b.val :=
      congrArg (fun c : Clause A => c.fst.val) eq
    apply Subtype.ext
    simpa only [erase_insert (out a), erase_insert (out b)] using
      congrArg (fun t => t.erase i) same
  have sub : L.attach.image f ⊆ required z \ required y := by
    intro _ h
    obtain ⟨p, _, rfl⟩ := mem_image.mp h
    exact unequal (s := extendPair p) (mem_insert_self i p.val) diff
  have h := card_le_card sub
  rwa [card_image_of_injective _ inj, card_attach, show #L = _ from
    card_powersetCard 2 (univ.erase i), card_erase_of_mem (mem_univ i), card_univ] at h

theorem cover (hv : 3 ≤ Fintype.card A) (S : Finset A) :
    ∃ L : Finset (Triple A), #L ≤ (#S + 2) / 3 ∧ ∀ i ∈ S, ∃ t ∈ L, i ∈ t.val := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · exact ⟨∅, by simp, by simp [empty]⟩
    by_cases small : #S ≤ 3
    · obtain ⟨t, st, tu, ct⟩ :=
        exists_subsuperset_card_eq (subset_univ S) small (by simpa using hv)
      let s : Triple A := ⟨t, mem_powersetCard.mpr ⟨tu,ct⟩⟩
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      exact ⟨{s}, by rw [card_singleton]; omega, fun i hi => ⟨s, mem_singleton_self _, st hi⟩⟩
    obtain ⟨t, ts, ct⟩ := exists_subset_card_eq (show 3 ≤ #S by omega)
    let s : Triple A := ⟨t, mem_powersetCard.mpr ⟨subset_univ _,ct⟩⟩
    have part := card_sdiff_add_card_eq_card ts
    have ss : S \ t ⊂ S := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨a,h⟩ := card_pos.mp (show 0 < #t by omega)
      exact ⟨a, ts h, by simp [h]⟩)
    obtain ⟨L, size, covers⟩ := ih _ ss
    refine ⟨insert s L, by have := card_insert_le s L; omega, ?_⟩
    intro i hi
    by_cases mi : i ∈ t
    · exact ⟨s, mem_insert_self _ _, mi⟩
    obtain ⟨u, ul, ui⟩ := covers i (mem_sdiff.mpr ⟨hi, mi⟩)
    exact ⟨u, mem_insert_of_mem ul, ui⟩

theorem guard_cover (y : A → Bool) (hv : 3 ≤ Fintype.card A) :
    ∃ G : Finset (Clause A), #G ≤ 7 * ((Fintype.card A + 2) / 3) ∧
      G ⊆ (required y)ᶜ ∧ ∀ z, z ≠ y → ∃ i ∈ G, i ∈ required z := by
  obtain ⟨L, size, covers⟩ := cover hv univ
  rw [card_univ] at size
  let F (s : Triple A) :=
    (univ.erase (fun i : ↥s.val => y i)).image (Sigma.mk s : _ → Clause A)
  have bound (s : Triple A) (_ : s ∈ L) : #(F s) ≤ 7 := by
    refine le_trans card_image_le ?_
    rw [card_erase_of_mem (mem_univ _), card_univ, eight]
  refine ⟨L.biUnion F, (card_biUnion_le_card_mul L F 7 bound).trans (by omega), ?_, ?_⟩
  · intro _ h
    obtain ⟨s, _, sig⟩ := mem_biUnion.mp h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp sig
    apply mem_compl.mpr
    intro inY
    exact (mem_erase.mp hp).1 (funext ((belongs y s p).mp inY)).symm
  intro z ne
  obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
  obtain ⟨s, sl, is⟩ := covers i (mem_univ _)
  refine ⟨signAt z s, mem_biUnion.mpr ⟨s, sl, ?_⟩, mem_image.mpr ⟨s, mem_univ _, rfl⟩⟩
  exact mem_image.mpr ⟨fun j => z j.val,
    mem_erase.mpr ⟨fun eq => diff (congrFun eq ⟨i,is⟩), mem_univ _⟩, rfl⟩

/-- For every binary direction, including the zero space, one translated
section of the stated dimension contains a single accepting point, and
even that point admits exactly one truth assignment. -/
theorem signed_section (W : Space (Clause A)) (hv : 136 ≤ Fintype.card A) :
    ∃ U ≤ W, dim U = (dim W + 7) / 8 ∧ ∃ x y, uniqueOn required x U y := by
  obtain ⟨y, choice⟩ := rank_at_assignment W
  obtain ⟨G, cost, off, hit⟩ := guard_cover y (by omega)
  obtain ⟨U, l, sz, x, h⟩ := section_of_ranks W required y hv
    (by simp [Fintype.card_fun]) (separation y) G cost off hit choice
  exact ⟨U, l, sz, x, y, h⟩

#print axioms signed_section

end
end PermissionSection
