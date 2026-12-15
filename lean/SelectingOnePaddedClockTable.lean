import ManyHiddenClockedKeys
import AdaptiveClockedKeyPredictions

/-!
One table for all prediction and simulation requirements at a tower stage.
The parameters of a hurdle include the scale and the candidate answers to
all shorter auxiliary queries.  There is no independence assumption about
the choice of such a prefix or of a prediction tree.
-/
namespace ClockChoice
open Finset HiddenClockKeys ClockPredictions

abbrev Addr (I W : Type) := I × (Bool × W)
variable {I W : Type} [DecidableEq I] [Fintype I] [DecidableEq W]

def marked (g : Table I W) : Finset (Addr I W) := univ.image (fun i => (i,g i))

theorem key {g : Table I W} {a : Addr I W} : a ∈ marked g ↔ g a.1 = a.2 := by
  rcases a with ⟨i,w⟩
  simp [marked]

theorem unique : Function.Injective (@marked I W _ _ _) := by
  intro g g' h
  funext i
  have : (i,g i) ∈ marked g := key.mpr rfl
  rw [h] at this
  exact (key.mp this).symm

variable [Fintype W]

/-- Counts full keys in every unrevealed row. If two prescribed keys
in one row are different then the filtered family must be empty. -/
theorem prescribed [Nonempty W] (T : Finset (Table I W)) (s : Finset (Addr I W)) :
    (((T.image marked).filter (s ⊆ ·)).card : ℝ) ≤
      Fintype.card (Table I W) / (Fintype.card (Bool × W) : ℝ) ^ s.card := by
  let U := T.filter (fun g => s ⊆ marked g)
  have eq : (T.image marked).filter (s ⊆ ·) = U.image marked := by
    ext g
    simp only [mem_filter,mem_image,U]
    constructor
    · rintro ⟨⟨h,mem,rfl⟩,sub⟩
      exact ⟨h,⟨mem,sub⟩,rfl⟩
    · rintro ⟨h,⟨mem,sub⟩,rfl⟩
      exact ⟨⟨h,mem,rfl⟩,sub⟩
  rw [eq,card_image_of_injective _ unique]
  by_cases empty : U = ∅
  · rw [empty,card_empty,Nat.cast_zero]; positivity
  obtain ⟨g,hg⟩ := nonempty_iff_ne_empty.mpr empty
  have single : Set.InjOn Prod.fst (s : Set (Addr I W)) := by
    intro a ha b hb same
    have sub := (mem_filter.mp hg).2
    exact Prod.ext same ((key.mp (sub ha)).symm.trans ((congrArg g same).trans
      (key.mp (sub hb))))
  let live := s.image Prod.fst
  let rest := univ \ live
  have restrict : Function.Injective
      (fun t : ↥U => fun i : ↥rest => t.val i.val) := by
    intro g h equal
    apply Subtype.ext
    funext i
    by_cases old : i ∈ live
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp old
      exact (key.mp ((mem_filter.mp g.property).2 ha)).trans
        (key.mp ((mem_filter.mp h.property).2 ha)).symm
    · exact congrFun equal ⟨i,mem_sdiff.mpr ⟨mem_univ _,old⟩⟩
  have nr : U.card ≤ Fintype.card (Bool × W) ^ rest.card := by
    simpa only [Fintype.card_coe,Fintype.card_fun] using
      Fintype.card_le_of_injective _ restrict
  have count : rest.card + s.card = Fintype.card I := by
    have val := card_sdiff_add_card_eq_card (subset_univ live)
    rw [card_univ,show live.card = s.card from card_image_of_injOn single] at val
    exact val
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← Nat.cast_pow,← Nat.cast_mul]
  apply Nat.cast_le.mpr
  unfold Table
  rw [Fintype.card_fun,← count,pow_add]
  exact Nat.mul_le_mul_right _ nr


/-- One scale with one accessible auxiliary answer vector. -/
structure Hurdle (I W : Type) [DecidableEq I] [Fintype I]
    [DecidableEq W] [Fintype W] where
  r : ℕ
  pos : 0 < r
  L : ℕ
  τ : ℝ
  th : 0 < τ
  count : ℕ
  probe : Fin count → Probe (Addr I W)

namespace Hurdle
variable (H : Hurdle I W)

def missed (g : Table I W) : Prop :=
  ∀ d : Finset (Addr I W), d ⊆ marked g → d.card < H.L * H.r →
    ∃ i, (H.probe i).Bad (marked g) H.τ H.r d

noncomputable def cost : ℝ :=
  (Fintype.card (Table I W) / (Fintype.card (Bool × W) : ℝ) ^ (H.L * H.r) *
      H.count ^ H.L) / ((H.τ/2) ^ (H.L * H.r))

theorem loss [Nonempty W] (T : Finset (Table I W)) (fail : ∀ g ∈ T, H.missed g) :
    (T.card : ℝ) ≤ H.cost := by
  have ht := H.th
  unfold cost
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← card_image_of_injective T unique]
  have estimate := Probe.missing_dictionary univ H.probe (T.image marked)
    H.r H.L H.pos H.τ (Fintype.card (Table I W) /
      (Fintype.card (Bool × W) : ℝ) ^ (H.L * H.r)) ht.le (by positivity)
  rw [card_univ,Fintype.card_fin] at estimate
  apply estimate
  · intro s size
    simpa only [size] using prescribed T s
  · intro h mem d sub small
    obtain ⟨g,hg,rfl⟩ := mem_image.mp mem
    obtain ⟨i,bad⟩ := fail g hg d sub small
    exact ⟨i, mem_univ _, bad⟩

end Hurdle

/-- Pay separately for each advice-indexed program and for each possible
(scale,prefix). The same g works for every entry in both lists. -/
theorem choose_table [Nonempty W] {S J : Type}
    (codes : Finset S) {q : ℕ} (program : S → Tree I W q)
    (m : ℕ) (cases : Finset J) (check : J → Hurdle I W)
    (budget :
      (codes.card : ℝ) * (4 ^ (Fintype.card I) / 3 ^ m *
        (Fintype.card W : ℝ) ^ (Fintype.card I) *
        (1+1/(Fintype.card W : ℝ)) ^ q)
      + (∑ j ∈ cases, (check j).cost) < Fintype.card (Table I W)) :
    ∃ g : Table I W,
      (∀ s ∈ codes, (fun i => (g i).1) ∉ ball m (run g (program s))) ∧
      ∀ j ∈ cases, ∃ d : Finset (Addr I W), d ⊆ marked g ∧
        d.card < (check j).L * (check j).r ∧
        ∀ u, ¬ ((check j).probe u).Bad (marked g) (check j).τ (check j).r d := by
  classical
  let good := fun s => wins (ball m) (program s) ∅ (fun _ => (false,Classical.arbitrary W))
  let bad := fun j => univ.filter (check j).missed
  let skip := codes.biUnion good ∪ cases.biUnion bad
  have pred := advice (ball m) _ (ball_bound m) codes program
  have total : ((cases.biUnion bad).card : ℝ) ≤ ∑ j ∈ cases, (check j).cost := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum fun j _ => (check j).loss _ fun _ h => (mem_filter.mp h).2
  have le : (skip.card : ℝ) ≤ ((codes.biUnion good).card : ℝ) + (cases.biUnion bad).card := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (card_union_le _ _)
  have small : (skip.card : ℝ) < Fintype.card (Table I W) :=
    (le.trans (add_le_add pred total)).trans_lt budget
  have missing : ¬ (univ : Finset (Table I W)) ⊆ skip := by
    intro sub
    have high := card_le_card sub
    rw [card_univ] at high
    exact not_le_of_gt small (Nat.cast_le.mpr high)
  obtain ⟨g,_,hg⟩ := not_subset.mp missing
  refine ⟨g,?_,?_⟩
  · intro s hs right
    apply hg
    apply mem_union.mpr
    left
    exact mem_biUnion.mpr ⟨s,hs,win_def.mpr ⟨by simp,right⟩⟩
  · intro j hj
    have ok : ¬ (check j).missed g := by
      intro h
      exact hg (mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h⟩⟩)))
    unfold Hurdle.missed at ok
    push_neg at ok
    exact ok

end ClockChoice

#print axioms ClockChoice.prescribed
#print axioms ClockChoice.choose_table
