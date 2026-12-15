import ExtractClock
import ExtractList
import ExtractRepeat

/-! Composition. No bucket, tag, correct guess or scoring condition occurs
in the data needed to run the search. The verifier is for the original input. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


open Walsh Reader

variable {U A J L S P W : Type} [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]
  {t r : ℕ}

structure Search (U A J L S P : Type) where
  reader : Reader P
  public : S → Word J → Bit → P
  loc : A → Option L → J
  menu : List (Guess U × A)
  check : Word L → Bool

abbrev Draw (U J S : Type) (t : ℕ) := S × Trial U J (Coins t)

namespace Search

variable (F : Search U A J L S P)

def reply (s : S) (h : Word J) (w : Coins t) := F.reader.call (F.public s h) w

def candidate (d : Draw U J S t) (a : Guess U × A) : Word L :=
  read F.loc (decode (ask (F.reply d.1) d.2) a.1) a.2

def once (d : Draw U J S t) : Option (Word L) :=
  first (fun a => test F.check (F.candidate d a)) F.menu

def run (tape : Fin r → Draw U J S t) := amplify F.once tape

theorem safe (tape : Fin r → Draw U J S t) (y : Word L)
    (h : F.run tape = some y) : F.check y = true := by
  apply amplify_sound _ _ _ _ _ h
  intro w z he
  obtain ⟨i,_,hi⟩ := first_some _ _ he
  exact test_some _ _ _ hi

theorem heavy_seed (s : S) (ht : ∀ a, a ∈ F.menu)
    (a : Word J) (d : A) (valid : F.check (read F.loc a d) = true)
    {η : ℝ} (pos : 0 < η)
    (heavy : η ≤ coeff (fun h => F.reader.mean (F.public s h) t) a)
    (size : 4 * (Fintype.card J:ℝ) ≤ (2:ℝ)^Fintype.card U * η^2) :
    3/4 ≤ 𝔼 w : Trial U J (Coins t), found (F.once (s,w)) := by
  have hc : response (F.reply s (t := t)) = fun h => F.reader.mean (F.public s h) t :=
    funext fun h => mean_eq _ _ _
  rw [← hc] at heavy
  apply le_trans (list_success U (F.reply s) a pos heavy size)
  apply expect_le_expect
  intro w _
  apply ind_mono
  intro good miss
  have hh := (first_none _ _).mp miss _ (ht (right w.1 a,d))
  change test F.check (read F.loc (decode (ask (F.reply s) w) (right w.1 a)) d) = none at hh
  rw [good] at hh
  simp [test,valid] at hh

variable [DecidableEq W] {X : Finset W} {E : W → Word J}
  {project : W → Word L} {K : ℕ} {η : ℝ}

theorem per_seed (s : S) (B : Finset W) (ht : ∀ a, a ∈ F.menu)
    (sep : Exposes E project F.loc X (K+1))
    (sub : B ⊆ X) (valid : ∀ x ∈ X, F.check (project x) = true)
    (pos : 0 < η) (rare : 1/(2:ℝ)^K ≤ η)
    (size : 4 * (Fintype.card J:ℝ) ≤ (2:ℝ)^Fintype.card U * η^2) :
    score E B (fun h => F.reader.mean (F.public s h) t) ≤
      η + 2 * 𝔼 w : Trial U J (Coins t), found (F.once (s,w)) := by
  let g := fun h => F.reader.mean (F.public s h) t
  have hg : ∀ h, -1 ≤ g h ∧ g h ≤ 1 := fun _ => mean_range _ _ _
  have z : 0 ≤ 𝔼 w : Trial U J (Coins t), found (F.once (s,w)) :=
    expect_nonneg fun _ _ => ind_nn _
  by_cases he : score E B g ≤ η
  · exact he.trans (le_add_of_nonneg_right (by positivity))
  have hn : B.Nonempty := by
    by_contra hn
    have hh : score E B g = 0 := by simp [score,Forced,hn]
    exact he (hh.le.trans pos.le)
  have hb : B.card ≤ K := by
    exact le_of_not_gt fun h => he ((large_bucket sep sub h g hg).trans rare)
  obtain ⟨a,d,x,hx,hr,hs⟩ := small_bucket sep sub (hb.trans (Nat.le_succ K)) hn g
  have hc := F.heavy_seed (t := t) s ht a d (by rw [hr]; exact valid x (sub hx)) pos
    ((le_of_not_ge he).trans hs) size
  have hu := (score_guard E B g hg).trans (expect_le univ_nonempty fun _ _ => ind_le _)
  change score E B g ≤ _
  linarith

variable [Fintype S] [Nonempty S]

theorem once_bound (ht : ∀ a, a ∈ F.menu)
    (sep : Exposes E project F.loc X (K+1))
    (bags : S → Finset W) (sub : ∀ s, bags s ⊆ X)
    (valid : ∀ x ∈ X, F.check (project x) = true)
    (pos : 0 < η) (rare : 1/(2:ℝ)^K ≤ η)
    (size : 4 * (Fintype.card J:ℝ) ≤ (2:ℝ)^Fintype.card U * η^2)
    (mean : 3*η ≤ F.reader.correlation F.public E bags t) :
    η ≤ 𝔼 d : Draw U J S t, found (F.once d) := by
  have he := mean.trans (expect_le_expect (fun s _ =>
    F.per_seed (t := t) s _ ht sep (sub s) valid pos rare size))
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect] at he
  rw [expect_pair]
  linarith

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 320000 in
/-- Success on any actual nonempty source. The size and clock tests below
are deterministic arithmetic, independent of the unknown solution count. -/
theorem yes {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]
    (A' : Search U A J L (Seed I q) P) {Y : Finset (Word I)}
    {tag : Word I → Word J} {proj : Word I → Word L} {δ B : ℝ}
    (hne : Y.Nonempty) (large : Fintype.card I + 2 ≤ q) (hq : 8 ≤ q)
    (perf : A'.reader.Performance A'.public tag (bucket Y) δ B)
    (ht : ∀ a, a ∈ A'.menu) (sep : Exposes tag proj A'.loc Y (K+1))
    (valid : ∀ x ∈ Y, A'.check (proj x) = true)
    (pos : 0 < η) (rare : 1/(2:ℝ)^K ≤ η)
    (size : 4 * (Fintype.card J:ℝ) ≤ (2:ℝ)^Fintype.card U * η^2)
    (steps : 0 < t) (clock : 4*B ≤ δ*t) (dpos : 0 < δ)
    (gap : 3*η ≤ 3/4 * δ * (3/(32*q))) (many : 1 ≤ r*η) :
    1/2 ≤ 𝔼 tape : Fin r → Draw U J (Seed I q) t, found (A'.run tape) := by
  have hm := gap.trans (mul_le_mul_of_nonneg_left (mass_floor tag Y hne large hq)
    (by positivity))
  have hb := A'.once_bound (t := t) ht sep (bucket (q := q) Y) (bucket_subset Y) valid pos rare size
    (hm.trans (capped perf steps clock))
  exact amplify_half A'.once r (many.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))

#print axioms safe
#print axioms yes
end Search
end
end PublicExtraction
