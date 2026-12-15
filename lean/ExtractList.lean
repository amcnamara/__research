import ExtractDeviation
import ExtractFrequency

/-! A callable Walsh list. The extractor makes one rectangular table of fresh
calls and guesses an affine sign pattern on its index set. The constant term
lets it keep the zero index. Positive correlation fixes the overall sign. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Walsh

abbrev Trial (U J C : Type) := Rows U J × ((J × Word U) → C)
abbrev Guess (U : Type) := Bit × Word U

variable {U J C : Type} [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]

def ask (reply : Word J → C → Bit) (w : Trial U J C) (j : J) (u : Word U) :=
  reply (eval w.1 u + delta j) (w.2 (j,u))

def adjust (a : Guess U) (u : Word U) := a.1 + inner u a.2

def decode (table : J → Word U → Bit) (a : Guess U) : Word J :=
  fun j => majority fun u => table j u + adjust a u

def right (r : Rows U J) (a : Word J) : Guess U :=
  (inner r.1 a,fun i => inner (r.2 i) a)

theorem right_eq (r : Rows U J) (a : Word J) (u : Word U) :
    adjust (right r a) u = inner (eval r u) a := by
  simp only [adjust,right,inner,eval,add_mul,sum_add_distrib]
  congr 1
  simp_rw [mul_sum,sum_mul,mul_assoc]
  exact sum_comm

variable [Fintype C] [AddCommGroup C]

def sample (F : Word J → C → ℝ) (j : J) (w : Trial U J C) (u : Word U) :=
  F (eval w.1 u) (w.2 (j,u))

theorem sample_one (F : Word J → C → ℝ) (j : J) (u : Word U) :
    (𝔼 w, sample F j w u) = 𝔼 h, 𝔼 c, F h c := by
  rw [expect_pair]
  have he (r : Rows U J) :
      (𝔼 t, sample F j (r,t) u) = 𝔼 c, F (eval r u) c :=
    onto_uniform (fun t : (J × Word U) → C => t (j,u))
      (by intros; rfl) (fun c => ⟨fun _ => c,rfl⟩) (F (eval r u))
  simp_rw [he]
  exact eval_uniform u (fun h => 𝔼 c, F h c)

theorem sample_two (F : Word J → C → ℝ) (j : J) (u v : Word U) (ne : u ≠ v) :
    (𝔼 w, sample F j w u * sample F j w v) =
      (𝔼 h, 𝔼 c, F h c) * (𝔼 h, 𝔼 c, F h c) := by
  rw [expect_pair]
  let G := fun h => 𝔼 c, F h c
  have he (r : Rows U J) :
      (𝔼 t, sample F j (r,t) u * sample F j (r,t) v) = G (eval r u) * G (eval r v) := by
    have sur : Function.Surjective (fun t : J × Word U → C => (t (j,u),t (j,v))) := by
      rintro ⟨a,b⟩
      exact ⟨fun z => if z.2=u then a else b,by simp [Ne.symm ne]⟩
    refine (onto_uniform (fun t : J × Word U → C => (t (j,u),t (j,v))) (by intros; rfl)
      sur (fun z => F (eval r u) z.1 * F (eval r v) z.2)).trans ?_
    rw [expect_pair]
    exact (Fintype.expect_mul_expect _ _).symm
  simp_rw [he]
  rw [eval_pair u v ne (fun z => G z.1 * G z.2),expect_pair]
  exact (Fintype.expect_mul_expect _ _).symm

def predicted (reply : Word J → C → Bit) (a : Word J) (w : Trial U J C)
    (j : J) (u : Word U) := ask reply w j u + adjust (right w.1 a) u

def corrected (reply : Word J → C → Bit) (a : Word J) (j : J) (h : Word J) (c : C) :=
  sign (reply (h+delta j) c + inner (h+delta j) a)

theorem predicted_eq (reply : Word J → C → Bit) (a : Word J) (w : Trial U J C)
    (j : J) (u : Word U) :
    sign (predicted reply a w j u + a j) = sample (corrected reply a j) j w u := by
  simp only [predicted,ask,right_eq,sample,corrected,inner_add,inner_delta,add_assoc]

def response (reply : Word J → C → Bit) (h : Word J) := 𝔼 c, sign (reply h c)

theorem corrected_eq (reply : Word J → C → Bit) (a : Word J) (j : J) :
    (𝔼 h, 𝔼 c, corrected reply a j h c) = coeff (response reply) a := by
  simp only [corrected,sign_add,← expect_mul]
  exact avg_shift (delta j) (fun h => response reply h * sign (inner h a))

theorem list_success (U : Type) [Fintype U] [DecidableEq U]
    (reply : Word J → C → Bit) (a : Word J) {η : ℝ} (pos : 0 < η)
    (heavy : η ≤ coeff (response reply) a)
    (size : 4 * (Fintype.card J:ℝ) ≤ (2:ℝ)^Fintype.card U * η^2) :
    3/4 ≤ 𝔼 w : Trial U J C, ind (decode (ask reply w) (right w.1 a) = a) := by
  refine many_majorities (predicted reply a) a _ (pos.trans_le heavy) ?_ ?_ ?_
  · intro j u
    simp_rw [predicted_eq]
    rw [sample_one,corrected_eq]
  · intro j u v h
    simp_rw [predicted_eq]
    rw [sample_two _ _ u v h,corrected_eq]
  · rw [word_card,Nat.cast_pow,Nat.cast_ofNat]
    exact size.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ pos.le heavy _) (by positivity))

#print axioms list_success
end Walsh
end
end PublicExtraction
