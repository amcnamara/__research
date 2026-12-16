import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Extends ClockPredictions.adaptive. A successful prediction at a public
row releases its *entire* key before later probes. In the second bound
the predictor must also hit a full key on a separate hidden row. Count
this intersection directly before spending the budget for programs.
-/

namespace PublicBlock
open Finset

abbrev Key (W : Type) := Bool × W
abbrev Table (I W : Type) := I → Key W

inductive Play {I : Type} (W : Type) (H : Finset I) : ℕ → Type
  | stop (out : I → Bool) : Play W H 0
  | ask {q : ℕ} (i : I) (key : Key W) (l r : Play W H q) : Play W H (q+1)
  | guess {q : ℕ} (i : I) (visible : i ∉ H) (b : Bool)
      (next : W → Play W H q) : Play W H (q+1)

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  {H : Finset I}

/-- Every guess must be right. The final output must agree on all
public rows. With need=true also require a positive hidden probe. -/
def pass (g : Table I W) {q : ℕ} : Play W H q → Bool → Prop
  | .stop b, need => need = false ∧ ∀ i ∉ H, (g i).1 = b i
  | .ask i k l r, need =>
      if g i = k then pass g r (need && decide (i ∉ H)) else pass g l need
  | .guess i _ b more, need => (g i).1 = b ∧ pass g (more (g i).2) need

noncomputable def wins {q : ℕ} (t : Play W H q) (F : Finset I)
    (d : Table I W) (need : Bool) : Finset (Table I W) := by
  classical
  exact univ.filter (fun g => (∀ i ∈ F, g i = d i) ∧ pass g t need)

theorem mem_wins {q : ℕ} {t : Play W H q} {F : Finset I}
    {d g : Table I W} {need : Bool} :
    g ∈ wins t F d need ↔ (∀ i ∈ F, g i = d i) ∧ pass g t need := by
  classical
  simp [wins]

omit [Fintype I] [Fintype W] [DecidableEq W] in
private theorem fill {F : Finset I} {d g : Table I W} {i : I} {w : Key W}
    (a : ∀ j ∈ F, g j = d j) (b : g i = w) :
    ∀ j ∈ insert i F, g j = Function.update d i w j := by
  intro j hj
  rcases mem_insert.mp hj with rfl | h
  · simp [b]
  · by_cases e : j = i
    · subst j; simp [b]
    rw [Function.update_of_ne e, a _ h]

private theorem end_bound (b : I → Bool) (F : Finset I) (d : Table I W) :
    (wins (Play.stop (H := H) b) F d false).card ≤
      2 ^ (H \ F).card * Fintype.card W ^ (univ \ F).card := by
  let pack : ↥(wins (Play.stop (H := H) b) F d false) →
      (↥(H \ F) → Bool) × (↥(univ \ F) → W) :=
    fun g => (fun i => (g.val i).1, fun i => (g.val i).2)
  have inj : Function.Injective pack := by
    intro g h he
    apply Subtype.ext
    funext i
    obtain ⟨a, u⟩ := mem_wins.mp g.property
    obtain ⟨c, v⟩ := mem_wins.mp h.property
    by_cases hi : i ∈ F
    · exact (a i hi).trans (c i hi).symm
    refine Prod.ext ?_
      (congrArg (fun z => z.2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩) he)
    by_cases hm : i ∈ H
    · exact congrArg (fun z => z.1 ⟨i, mem_sdiff.mpr ⟨hm, hi⟩⟩) he
    rw [pass] at u v
    exact (u.2 i hm).trans (v.2 i hm).symm
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
    using Fintype.card_le_of_injective pack inj

noncomputable def rate (K : ℝ) (q : ℕ) (need : Bool) : ℝ :=
  (1+1/K)^q * if need then (q:ℝ)/(2*K) else 1

noncomputable def cap (K : ℝ) (H F : Finset I) (q : ℕ) (need : Bool) : ℝ :=
  2 ^ (H \ F).card * K ^ (univ \ F).card * rate K q need

variable {K : ℝ}

private theorem step (pos : 0 < K) (q : ℕ) (need : Bool) :
    rate K q need * (1 + 1/K) ≤ rate K (q+1) need := by
  unfold rate
  rw [pow_succ, mul_right_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases need
  · exact le_rfl
  simp only [if_true, Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

private theorem stay (pos : 0 < K) (H F : Finset I) (q : ℕ) (need : Bool) :
    cap K H F q need ≤ cap K H F (q+1) need := by
  unfold cap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (step pos q need)
  exact le_mul_of_one_le_right (by unfold rate; split <;> positivity)
    (le_add_of_nonneg_right (by positivity))

private theorem hit_rate (pos : 0 < K) (q : ℕ) (need : Bool) :
    rate K q need + rate K q false / (2*K) ≤ rate K (q+1) need := by
  cases need
  · apply le_trans _ (step pos q false)
    rw [mul_add, mul_one]
    have nn : 0 ≤ rate K q false := by simp [rate]; positivity
    exact add_le_add le_rfl ((div_le_div_of_nonneg_left nn pos
      (le_mul_of_one_le_left pos.le (by norm_num : (1:ℝ) ≤ 2))).trans_eq (by ring))
  · unfold rate
    simp only [if_true, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [mul_one, mul_right_comm _ (1+1/K)]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (a := (1:ℝ)) (show 0 ≤ 1/K by positivity)))
    exact le_of_eq (by ring)

private theorem split_cost (pos : 0 < K) (H F : Finset I) (i : I) (h : i ∉ F)
    (q : ℕ) (need : Bool) :
    cap K H F q need + cap K H (insert i F) q (need && decide (i ∉ H)) ≤
      cap K H F (q+1) need := by
  unfold cap
  rw [sdiff_insert, sdiff_insert, ← card_erase_add_one (mem_sdiff.mpr ⟨mem_univ i,h⟩),
    pow_succ K]
  by_cases hi : i ∈ H
  · rw [← card_erase_add_one (mem_sdiff.mpr ⟨hi,h⟩), pow_succ (2:ℝ)]
    simp only [hi, not_true_eq_false, decide_false, Bool.and_false]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit_rate pos q need)
       (show 0 ≤ (2 ^ ((H \ F).erase i).card * 2) *
         (K ^ ((univ \ F).erase i).card * K) by positivity))
    apply le_of_eq
    field_simp
    ring
  · rw [Finset.erase_eq_of_not_mem (show i ∉ H \ F from fun e => hi (mem_sdiff.mp e).1)]
    simp only [hi, not_false_eq_true, decide_true, Bool.and_true]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (step pos q need)
        (show 0 ≤ 2 ^ (H \ F).card * (K ^ ((univ \ F).erase i).card * K) by positivity))
    apply le_of_eq
    field_simp
    ring

/-- Both the ordinary prediction bound and the joint charge for a
positive hidden test along a correct transcript. A guess node reveals
the whole key after testing the label. Even when the answer is known
beforehand, the same row can be queried again later. -/
theorem adaptive [Nonempty W] {q : ℕ} (t : Play W H q)
    (F : Finset I) (d : Table I W) (need : Bool) (sep : need = true → Disjoint H F) :
    ((wins t F d need).card : ℝ) ≤ cap (Fintype.card W) H F q need := by
  have pos : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  induction t generalizing F d need with
  | stop b =>
    cases need
    · simpa [cap, rate] using (Nat.cast_le (α := ℝ) |>.mpr (end_bound (H := H) b F d))
    have none : wins (Play.stop (H := H) b) F d true = ∅ := by
      ext g
      simp [mem_wins, pass]
    rw [none]
    simp [cap, rate]
  | @ask q i w l r ihl ihr =>
    by_cases h : i ∈ F
    · have out : (need && decide (i ∉ H)) = need := by
        cases need
        · rfl
        have fresh : i ∉ H := fun hi => Finset.disjoint_left.mp (sep rfl) hi h
        simp [fresh]
      have sub : wins (.ask i w l r) F d need ⊆
          wins (if d i = w then r else l) F d need := by
        intro g hg
        obtain ⟨a,b⟩ := mem_wins.mp hg
        apply mem_wins.mpr
        refine ⟨a,?_⟩
        rw [pass, a i h, out] at b
        split <;> rename_i test <;> simpa [test] using b
      refine (Nat.cast_le.mpr (card_le_card sub)).trans (le_trans ?_ (stay pos H F q need))
      split
      · exact ihr F d need sep
      · exact ihl F d need sep
    have sub : wins (.ask i w l r) F d need ⊆
        wins l F d need ∪
        wins r (insert i F) (Function.update d i w) (need && decide (i ∉ H)) := by
      intro g hg
      obtain ⟨a,b⟩ := mem_wins.mp hg
      rw [pass] at b
      split at b
      · rename_i eq
        exact mem_union.mpr (.inr (mem_wins.mpr ⟨fill a eq,b⟩))
      exact mem_union.mpr (.inl (mem_wins.mpr ⟨a,b⟩))
    refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))).trans ?_
    rw [Nat.cast_add]
    refine le_trans (add_le_add (ihl F d need sep) ?_) (split_cost pos H F i h q need)
    -- At a hit, the right child no longer needs another one.
    apply ihr
    intro remains
    obtain ⟨trueNeed, fresh⟩ := Bool.and_eq_true _ _ |>.mp remains
    exact Finset.disjoint_insert_right.mpr ⟨of_decide_eq_true fresh, sep trueNeed⟩
  | @guess q i out b more ih =>
    by_cases h : i ∈ F
    · have sub : wins (.guess i out b more) F d need ⊆ wins (more (d i).2) F d need := by
        intro g hg
        obtain ⟨a,c⟩ := mem_wins.mp hg
        rw [pass, a i h] at c
        exact mem_wins.mpr ⟨a,c.2⟩
      exact (Nat.cast_le.mpr (card_le_card sub)).trans
        ((ih _ F d need sep).trans (stay pos H F q need))
    let branch : W → Finset (Table I W) :=
      fun v => wins (more v) (insert i F) (Function.update d i (b,v)) need
    have sub : wins (.guess i out b more) F d need ⊆ univ.biUnion branch := by
      intro g hg
      obtain ⟨a,c⟩ := mem_wins.mp hg
      rw [pass] at c
      exact mem_biUnion.mpr ⟨(g i).2, mem_univ _, mem_wins.mpr
        ⟨fill a (Prod.ext c.1 rfl),c.2⟩⟩
    refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    have sep' : need = true → Disjoint H (insert i F) := fun test =>
      Finset.disjoint_insert_right.mpr ⟨out,sep test⟩
    refine (sum_le_sum (s := (univ : Finset W)) (fun v _ =>
      ih v _ (Function.update d i (b,v)) need sep')).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    refine le_trans ?_ (stay pos H F q need)
    unfold cap
    rw [sdiff_insert, sdiff_insert,
      Finset.erase_eq_of_not_mem (show i ∉ H \ F from fun e => out (mem_sdiff.mp e).1),
      ← card_erase_add_one (mem_sdiff.mpr ⟨mem_univ i,h⟩),
      pow_succ (Fintype.card W : ℝ)]
    exact le_of_eq (by ring)

/-- Unconditioned probability after the last-correct-label check,
with independent uniform keys. The denominator is the size of the
entire table space, including the wrong predictions. -/
theorem winning_hit [Nonempty W] {q : ℕ} (t : Play W H q) (d : Table I W)
    (need : Bool) :
    ((wins t ∅ d need).card : ℝ) / Fintype.card (Table I W) ≤
      (2:ℝ)^H.card / 2^(Fintype.card I) *
        ((1 + 1/(Fintype.card W:ℝ)) ^ q *
          if need then (q:ℝ)/(2*(Fintype.card W:ℝ)) else 1) := by
  have pos : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have raw := adaptive t ∅ d need (fun _ => disjoint_empty_right _)
  refine (div_le_div_of_nonneg_right raw (by positivity)).trans ?_
  simp only [Table, Key, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, cap, rate, sdiff_empty,
    card_univ, mul_pow]
  apply le_of_eq
  cases need <;> simp only [if_true, Bool.false_eq_true, if_false] <;> field_simp <;> ring

#print axioms adaptive
#print axioms winning_hit
end PublicBlock
