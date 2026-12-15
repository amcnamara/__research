import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Every cell holds one key. A probe names a cell and a full candidate key.
The label is the first bit. No limitation on between-probe computations.
-/
namespace ClockPredictions
open Finset

inductive Tree (I W : Type) : ℕ → Type
  | stop (out : I → Bool) : Tree I W 0
  | ask {q : ℕ} (i : I) (word : Bool × W) (no yes : Tree I W q) : Tree I W (q+1)

variable {I W : Type} [DecidableEq I] [Fintype I] [DecidableEq W] [Fintype W]

abbrev Table (I W : Type) := I → Bool × W

def run {q : ℕ} (g : Table I W) : Tree I W q → (I → Bool)
  | .stop b => b
  | .ask i w l r => if g i = w then run g r else run g l

def wins (ok : (I → Bool) → Finset (I → Bool)) {q : ℕ} (t : Tree I W q)
    (F : Finset I) (d : Table I W) : Finset (Table I W) :=
  univ.filter fun g => (∀ i ∈ F, g i = d i) ∧ (fun i => (g i).1) ∈ ok (run g t)

theorem win_def {ok : (I → Bool) → Finset (I → Bool)} {q : ℕ} {t : Tree I W q}
    {F : Finset I} {d g : Table I W} :
    g ∈ wins ok t F d ↔ (∀ i ∈ F, g i = d i) ∧ (fun i => (g i).1) ∈ ok (run g t) := by
  simp [wins]

variable (ok : (I → Bool) → Finset (I → Bool))

theorem stop_bound (b : I → Bool) (F : Finset I) (d : Table I W) :
    (wins ok (.stop b) F d).card ≤ (ok b).card * Fintype.card W ^ (univ \ F).card := by
  let pack : ↥(wins ok (.stop b) F d) → ↥(ok b) × (↥(univ \ F) → W) :=
    fun g => (⟨fun i => (g.val i).1, (win_def.mp g.property).2⟩, fun i => (g.val i).2)
  have inj : Function.Injective pack := by
    intro g h eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ F
    · exact ((win_def.mp g.property).1 i hi).trans ((win_def.mp h.property).1 i hi).symm
    · exact Prod.ext (congrArg (fun z => z.1.val i) eq)
        (congrArg (fun z => z.2 ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩) eq)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
    using Fintype.card_le_of_injective pack inj

/-- The probability of an independently uniform label vector hitting an
allowed set increases by a factor of at most 1+1/T per adaptive probe.
Already confirmed cells in F contribute no new degree of freedom. -/
theorem adaptive [Nonempty W] (V : ℝ) (volume : ∀ b, ((ok b).card : ℝ) ≤ V)
    {q : ℕ} (t : Tree I W q) (F : Finset I) (d : Table I W) :
    ((wins ok t F d).card : ℝ) ≤
      V * (Fintype.card W : ℝ) ^ (univ \ F).card * (1+1/(Fintype.card W : ℝ)) ^ q := by
  have hv := (Nat.cast_nonneg _).trans (volume (fun _ => false))
  have ht : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  induction t generalizing F d with
  | stop b =>
    rw [pow_zero, mul_one]
    exact (Nat.cast_le.mpr (stop_bound ok b F d) |>.trans
      (by push_cast; exact mul_le_mul_of_nonneg_right (volume b) (by positivity)))
  | @ask q i w l r ihl ihr =>
    by_cases h : i ∈ F
    · have choice : wins ok (.ask i w l r) F d ⊆
          wins ok (if d i = w then r else l) F d := by
        intro g hg
        obtain ⟨a,b⟩ := win_def.mp hg
        apply win_def.mpr
        refine ⟨a,?_⟩
        rw [run, a i h] at b
        split <;> rename_i test <;> simpa only [test, if_true, if_false] using b
      refine (Nat.cast_le.mpr (card_le_card choice)).trans ?_
      rw [pow_succ, ← mul_assoc]
      apply le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
        |>.trans' ?_
      split
      · exact ihr F d
      · exact ihl F d
    have sub : wins ok (.ask i w l r) F d ⊆
        wins ok l F d ∪ wins ok r (insert i F) (Function.update d i w) := by
      intro g hg
      obtain ⟨a,b⟩ := win_def.mp hg
      rw [run] at b
      by_cases eq : g i = w
      · refine mem_union.mpr (.inr (win_def.mpr ⟨?_,by simpa only [eq, if_true] using b⟩))
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simp [eq]
        · have ne : j ≠ i := by rintro rfl; contradiction
          rw [Function.update_of_ne ne, a j hj]
      · exact mem_union.mpr (.inl (win_def.mpr ⟨a,by simpa only [eq, if_false] using b⟩))
    refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add (ihl F d) (ihr (insert i F) (Function.update d i w))).trans ?_
    rw [sdiff_insert, ← card_erase_add_one (mem_sdiff.mpr ⟨mem_univ i,h⟩),
      pow_succ _ ((univ \ F).erase i).card, pow_succ]
    apply le_of_eq
    field_simp
    ring

/-- A summary computed from the hidden table may choose any tree in
the menu, even if the summary itself costs no probes. -/
theorem advice [Nonempty W] (V : ℝ) (volume : ∀ b, ((ok b).card : ℝ) ≤ V)
    {q : ℕ} {S : Type} (codes : Finset S) (menu : S → Tree I W q) :
    ((codes.biUnion (fun s => wins ok (menu s) ∅
        (fun _ => (false,Classical.arbitrary W)))).card : ℝ) ≤
      codes.card * (V * (Fintype.card W : ℝ) ^ (Fintype.card I) *
        (1+1/(Fintype.card W : ℝ)) ^ q) := by
  let blank : Table I W := fun _ => (false,Classical.arbitrary W)
  refine (Nat.cast_le.mpr (card_biUnion_le (t := fun s => wins ok (menu s) ∅ blank))).trans ?_
  rw [Nat.cast_sum]
  simpa only [sdiff_empty, card_univ, sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := codes) (fun s _ => adaptive ok V volume (menu s) ∅ blank))

def ball (m : ℕ) (b : I → Bool) : Finset (I → Bool) :=
  univ.filter fun a => m ≤ (univ.filter (fun i => a i = b i)).card

theorem ball_bound (m : ℕ) (b : I → Bool) :
    ((ball m b).card : ℝ) ≤ 4 ^ Fintype.card I / 3 ^ m := by
  have each (i : I) : ∑ z : Bool, (if z = b i then (3:ℝ) else 1) = 4 := by
    rw [Fintype.sum_bool]; cases b i <;> norm_num
  have total : (∑ a : I → Bool, ∏ i, if a i = b i then (3:ℝ) else 1) =
      4 ^ Fintype.card I := by
    rw [← Fintype.prod_sum (fun i (z : Bool) => if z = b i then (3:ℝ) else 1)]
    simp only [each, prod_const, card_univ]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← total]
  calc
    _ = ∑ _ ∈ ball m b, (3:ℝ)^m := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ ball m b, ∏ i, if a i = b i then (3:ℝ) else 1 := by
      apply sum_le_sum
      intro a ha
      rw [← prod_filter, prod_const]
      exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp ha).2
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro a _ _
      rw [← prod_filter, prod_const]
      positivity

#print axioms adaptive
#print axioms advice
#print axioms ball_bound

end ClockPredictions
