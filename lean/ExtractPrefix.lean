import ExtractBase

/-! Exact width law, prefixes and isolation. Only the unconditional seed is sampled. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

@[simp] theorem ind_yes {p : Prop} (h : p) : ind p = 1 := by simp [ind,h]
@[simp] theorem ind_no {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind,h]
theorem ind_nn (p : Prop) : 0 ≤ ind p := by by_cases h : p <;> simp [h]
theorem ind_le (p : Prop) : ind p ≤ 1 := by by_cases h : p <;> simp [h]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_yes hp,ind_yes (h hp)]
  · rw [ind_no hp]; exact ind_nn _

def cut {m n : ℕ} (h : m ≤ n) (v : Bits n) : Bits m := fun i => v (Fin.castLE h i)

theorem cut_uniform {m n : ℕ} (h : m ≤ n) (f : Bits m → ℝ) :
    (𝔼 x, f (cut h x)) = 𝔼 y, f y := by
  refine onto_uniform _ (by intros; rfl) ?_ f
  intro y
  refine ⟨fun i => if hi : i.val < m then y ⟨i.val,hi⟩ else 0,?_⟩
  funext i
  simp [cut]

def hit {m n : ℕ} (h : m ≤ n) (v : Bits n) : ℝ := ind (cut h v = 0)

theorem hit_prob {m n} (h : m ≤ n) : (𝔼 x, hit h x) = 1/(2:ℝ)^m := by
  unfold hit
  rw [cut_uniform h (fun v => ind (v = 0)),expect_eq_sum_div_card]
  have hs : (∑ x : Bits m, ind (x = 0)) = 1 := by
    rw [sum_eq_single 0]
    · simp
    · intro x _ hx; exact ind_no hx
    · simp
  rw [hs,card_univ]
  simp [Bits]

variable {I : Type} [Fintype I] [DecidableEq I] {m n q : ℕ}

def bag (X : Finset (Word I)) (h : m ≤ n) (r : Rows I (Fin n)) :=
  X.filter fun x => cut h (eval r x) = 0

theorem one_hit (X : Finset (Word I)) (h : m ≤ n) (r : Rows I (Fin n))
    (x : Word I) (hx : x ∈ X) :
    hit h (eval r x) - ∑ y ∈ X.erase x, hit h (eval r x) * hit h (eval r y)
    ≤ ind (bag X h r = {x}) := by
  by_cases hy : ∃ y ∈ X.erase x, cut h (eval r y) = 0
  · obtain ⟨y,hy,he⟩ := hy
    have hs := single_le_sum (s := X.erase x)
      (f := fun y => hit h (eval r x) * hit h (eval r y))
      (fun _ _ => mul_nonneg (ind_nn _) (ind_nn _)) hy
    have ho : hit h (eval r y) = 1 := ind_yes he
    dsimp only at hs
    rw [ho,mul_one] at hs
    exact (sub_nonpos.mpr hs).trans (ind_nn _)
  · have hi : hit h (eval r x) ≤ ind (bag X h r = {x}) := by
      apply ind_mono
      intro he
      ext y
      simp only [bag,mem_filter,mem_singleton]
      refine ⟨fun h' => ?_,by rintro rfl; exact ⟨hx,he⟩⟩
      exact Classical.byContradiction fun hne => hy ⟨y,mem_erase.mpr ⟨hne,h'.1⟩,h'.2⟩
    exact (sub_le_self _ (sum_nonneg fun _ _ => mul_nonneg (ind_nn _) (ind_nn _))).trans hi

theorem isolate (X : Finset (Word I)) (h : m ≤ n) :
    (X.card:ℝ) * (1/2^m) - ((X.card:ℝ) * (1/2^m))^2 ≤
    𝔼 r, ind ((bag X h r).card = 1) := by
  let p : ℝ := 1/2^m
  have hs (x : Word I) (hx : x ∈ X) :
      p - X.card * (p*p) ≤ 𝔼 r, ind (bag X h r = {x}) := by
    apply le_trans _ (expect_le_expect (s := univ) (fun r _ => one_hit X h r x hx))
    rw [expect_sub_distrib,eval_uniform x (hit h),hit_prob,expect_sum_comm]
    apply sub_le_sub_left
    have hl := sum_le_card_nsmul (X.erase x)
      (fun y => 𝔼 r, hit h (eval r x) * hit h (eval r y)) (p*p) (by
        intro y hy
        dsimp only
        rw [eval_pair x y (Ne.symm (mem_erase.mp hy).1) (fun z => hit h z.1 * hit h z.2),
          expect_pair,← Fintype.expect_mul_expect,hit_prob])
    rw [nsmul_eq_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (mul_self_nonneg _))
  calc
    _ = ∑ _x ∈ X, (p - X.card * (p*p)) := by rw [sum_const,nsmul_eq_mul]; unfold p; ring
    _ ≤ ∑ x ∈ X, 𝔼 r, ind (bag X h r = {x}) := sum_le_sum hs
    _ = 𝔼 r, ∑ x ∈ X, ind (bag X h r = {x}) := (expect_sum_comm _ _ _).symm
    _ ≤ _ := expect_le_expect fun r _ => by
      by_cases hc : (bag X h r).card = 1
      · rw [ind_yes hc]
        obtain ⟨x,hx⟩ := card_eq_one.mp hc
        have hm : x ∈ X := filter_subset _ _ (show x ∈ bag X h r by simp [hx])
        simp [hx,ind,hm]
      · rw [ind_no hc]
        apply le_of_eq
        exact sum_eq_zero (fun x _ => ind_no (by intro he; simp [he] at hc))

theorem pick_width (X : Finset (Word I)) (hne : X.Nonempty) (h : Fintype.card I + 1 ≤ n) :
    ∃ m, ∃ hm : m ≤ n, 3/16 ≤ 𝔼 r, ind ((bag X hm r).card = 1) := by
  have hX := card_le_univ X
  rw [word_card] at hX
  have hu : 2*X.card ≤ 2^n := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 2 > 0) h)
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_right 2 hX
  have ex : ∃ i : ℕ, 2*X.card ≤ 2^i := ⟨n,hu⟩
  let t := Nat.find ex
  have h₁ : 2*X.card ≤ 2^t := Nat.find_spec ex
  have h₂ : 2^t ≤ 4*X.card := by
    have hp := card_pos.mpr hne
    by_cases hz : t = 0
    · rw [hz,pow_zero]; omega
    · have hs : t-1 < Nat.find ex := show t-1 < t by omega
      have hn : ¬ 2*X.card ≤ 2^(t-1) := Nat.find_min ex hs
      have he : 2^t = 2^(t-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      omega
  refine ⟨t,Nat.find_min' ex hu,le_trans ?_ (isolate X _)⟩
  have ha : 2*(X.card:ℝ) ≤ 2^t := by exact_mod_cast h₁
  have hb : (2:ℝ)^t ≤ 4*X.card := by exact_mod_cast h₂
  have lo : 1/4 ≤ (X.card:ℝ) * (1/2^t) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]; linarith
  have hi : (X.card:ℝ) * (1/2^t) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  nlinarith

abbrev Seed (I : Type) (q : ℕ) := (Fin q × Fin q) × Rows I (Fin (q-1))
def width (p : Fin q × Fin q) := if p.2.val < 4 then 0 else p.1.val

theorem width_le (p : Fin q × Fin q) : width p ≤ q-1 := by
  unfold width
  split <;> omega

def bucket (X : Finset (Word I)) (s : Seed I q) := bag X (width_le s.1) s.2

theorem bucket_subset (X : Finset (Word I)) (s : Seed I q) : bucket X s ⊆ X :=
  filter_subset _ _

theorem seed_floor (X : Finset (Word I)) (hne : X.Nonempty)
    (size : Fintype.card I + 2 ≤ q) (hq : 8 ≤ q) :
    3/(32*q) ≤ 𝔼 s : Seed I q, ind ((bucket X s).card = 1) := by
  obtain ⟨t,ht,he⟩ := pick_width (n := q-1) X hne (by omega)
  let u : Fin q := ⟨t,by omega⟩
  let S := univ.filter (fun v : Fin q => 4 ≤ v.val)
  have hS : q-4 ≤ S.card := by
    rw [← card_fin (q-4)]
    exact card_le_card_of_injOn (fun i => ⟨i.val+4,by omega⟩)
      (by intro i _; exact mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩)
      (by intro i _ j _ heq; exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val heq)))
  let f := fun a b : Fin q => 𝔼 r, ind ((bucket X ((a,b),r)).card = 1)
  have hn (a b : Fin q) : 0 ≤ f a b := expect_nonneg fun _ _ => ind_nn _
  have ht' (b : Fin q) (hb : b ∈ S) : 3/16 ≤ f u b := by
    have hw : width (u,b) = t := if_neg (not_lt.mpr (mem_filter.mp hb).2)
    have hc (m : ℕ) (hm : m ≤ q-1) (ha : m = t) :
        3/16 ≤ 𝔼 r, ind ((bag X hm r).card = 1) := by subst m; exact he
    exact hc (width (u,b)) (width_le (u,b)) hw
  rw [expect_pair,expect_pair]
  change _ ≤ 𝔼 a, 𝔼 b, f a b
  have hqr : (8:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℝ) < q := by linarith
  rw [expect_eq_sum_div_card,card_fin,le_div_iff₀ hpos]
  apply le_trans _ (single_le_sum (f := fun a => 𝔼 b, f a b)
    (fun a _ => expect_nonneg fun b _ => hn a b) (mem_univ u))
  dsimp only
  rw [expect_eq_sum_div_card,card_fin,le_div_iff₀ hpos]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := S) (hn u))
  apply le_trans _ (sum_le_sum ht')
  rw [sum_const,nsmul_eq_mul]
  have hc : (q:ℝ) ≤ 2*S.card := by exact_mod_cast (show q ≤ 2*S.card by omega)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hc hpos.le]

#print axioms seed_floor

end
end PublicExtraction
