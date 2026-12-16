import TheTwoSidesOfAHiddenParity
import Mathlib.Data.ZMod.Basic

/- A truth table on h positions and a parity of any support. We assume
a degree bound for each coordinate on either ordered reading as the
address directions vary, with the common offset fixed. No assumption
is made on which subset of the sections gives two different words. -/

namespace LightSections

open Finset

abbrev Bit := ZMod 2

variable {A B I : Type*} [DecidableEq A]

/-- Linear combinations of the squarefree monomials through degree d. -/
inductive Low (d : ℕ) : (Finset A → Bit) → Prop
  | term (T : Finset A) (w : Bit) (h : T.card ≤ d) :
      Low d (fun S => if T ⊆ S then w else 0)
  | plus {f g} : Low d f → Low d g → Low d (fun S => f S + g S)

variable {d e : ℕ} {f g : Finset A → Bit}

theorem Low.constant (d : ℕ) (v : Bit) : Low (A := A) d (fun _ => v) := by
  simpa using (Low.term (d := d) (∅ : Finset A) v (by simp))

theorem Low.raise (hf : Low d f) (h : d ≤ e) : Low e f := by
  induction hf with
  | term T w ht => exact .term _ _ (ht.trans h)
  | plus _ _ ih ik => exact .plus ih ik

theorem Low.times (hf : Low d f) (hg : Low e g) :
    Low (d+e) (fun S => f S * g S) := by
  induction hf with
  | plus _ _ ia ib =>
    simp only [add_mul]
    exact .plus ia ib
  | term T w ht =>
    induction hg with
    | plus _ _ ia ib =>
      simp only [mul_add]
      exact .plus ia ib
    | term U v hu =>
      have h := (card_union_le T U).trans (Nat.add_le_add ht hu)
      convert Low.term (T ∪ U) (w*v) h using 1
      funext S
      by_cases a : T ⊆ S <;> by_cases b : U ⊆ S <;>
        simp [union_subset_iff,a,b]

theorem Low.onBall (hf : Low d f)
    (light : ∀ S : Finset A, S.card ≤ d → f S = 0) :
    ∀ S, f S = 0 := by
  have expand : ∃ c : Finset A → Bit, (∀ T, d < T.card → c T = 0) ∧
      ∀ S, f S = ∑ T ∈ S.powerset, c T := by
    clear light
    induction hf with
    | term T w ht =>
      refine ⟨fun U => if U = T then w else 0, ?_, ?_⟩
      · intro U hn
        exact if_neg (fun h => by subst U; exact Nat.not_le.mpr hn ht)
      · intro S
        simp [mem_powerset]
    | plus _ _ ia ib =>
      obtain ⟨a,h₁,h₂⟩ := ia
      obtain ⟨b,h₃,h₄⟩ := ib
      exact ⟨fun U => a U + b U, fun T h => by simp [h₁ T h,h₃ T h],
        fun S => by simp only [sum_add_distrib,h₂,h₄]⟩
  obtain ⟨c,h₁,h₂⟩ := expand
  have kill := HiddenSides.smallWords d c h₁ (fun S h => (h₂ S).symm.trans (light S h))
  intro S
  rw [h₂]
  exact sum_eq_zero (fun T _ => kill T)

theorem Low.linear (F : I → Finset A → Bit) (h : ∀ i, Low d (F i)) (P : Finset I) :
    Low d (fun S => ∑ i ∈ P, F i S) := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa using (Low.constant (A := A) d 0)
  | @insert i p hi ih => simp only [sum_insert hi]; exact .plus (h i) ih

theorem Low.table (F : I → Finset A → Bit) (h : ∀ i, Low d (F i)) (J : List I)
    (g : List Bit → Bit) :
    Low (J.length*d) (fun S => g (J.map (fun i => F i S))) := by
  induction J generalizing g with
  | nil => exact Low.constant (A := A) _ (g [])
  | cons i J ih =>
    have x := h i
    have y := Low.plus (Low.constant d 1) x
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have p := y.times (ih (fun t => g (0::t)))
    have q := x.times (ih (fun t => g (1::t)))
    convert p.plus q using 1
    funext S
    simp only [List.map_cons]
    generalize F i S = v
    have cases : v = 0 ∨ v = 1 := (show ∀ w : Bit, w = 0 ∨ w = 1 by decide) v
    rcases cases with rfl | rfl <;> simp [show (1:Bit)+1=0 by decide]

def answer (P : Finset I) (J : List I) (g : List Bit → Bit) (x : I → Bit) : Bit :=
  (∑ i ∈ P, x i) + g (J.map x)

theorem response (F : Finset A → I → Bit) (h : ∀ i, Low d (fun S => F S i))
    (P : Finset I) (J : List I) (g : List Bit → Bit) :
    Low (max 1 J.length*d) (fun S => answer P J g (F S)) := by
  have h₁ : d ≤ max 1 J.length*d := by
    simpa using Nat.mul_le_mul_right d (le_max_left 1 J.length)
  have h₂ := Nat.mul_le_mul_right d (le_max_right 1 J.length)
  exact Low.plus ((Low.linear (fun i S => F S i) h P).raise h₁)
    ((Low.table (fun i S => F S i) h J g).raise h₂)

/-- The change of bit is an unordered condition. An offset can be arbitrary,
provided the test covers it or another one with the same relevant readings. -/
theorem separates (P : Finset I) (J : List I) (g : List Bit → Bit)
    (X Y : Finset A → B → I → Bit)
    (hx : ∀ b i, Low d (fun S => X S b i))
    (hy : ∀ b i, Low d (fun S => Y S b i))
    (test : ∀ S : Finset A, S.card ≤ d + max 1 J.length*d →
      ∀ b, X S b ≠ Y S b → answer P J g (X S b) ≠ answer P J g (Y S b)) :
    ∀ S b, X S b ≠ Y S b → answer P J g (X S b) ≠ answer P J g (Y S b) := by
  intro S b live bad
  apply live
  funext i
  have p := response (fun T => X T b) (hx b) P J g
  have q := response (fun T => Y T b) (hy b) P J g
  have failure := ((hx b i).plus (hy b i)).times
    ((Low.constant _ 1).plus (p.plus q))
  have equal : ∀ t : Bit, t + t = 0 := by decide
  have different : ∀ t u : Bit, t ≠ u → 1 + (t + u) = 0 := by decide
  have hz := failure.onBall (by
    intro T h
    by_cases hxy : X T b = Y T b
    · simp only [hxy,equal,zero_mul]
    · simp only [different _ _ (test T h b hxy),mul_zero]) S
  simp only [bad,equal,add_zero,mul_one] at hz
  exact (show ∀ t u : Bit, t + u = 0 → t = u by decide) _ _ hz

/-- Altering both readings by one common offset, zero on the
selected positions, adds the same parity to the two answers. -/
theorem shifted (P : Finset I) (J : List I) (g : List Bit → Bit)
    (x v : I → Bit) (fixed : ∀ i ∈ J, v i = 0) :
    answer P J g (fun i => x i + v i) = answer P J g x + ∑ i ∈ P, v i := by
  have h : J.map (fun i => x i + v i) = J.map x := by
    apply List.map_congr_left
    exact fun i hi => add_eq_left.mpr (fixed i hi)
  simp only [answer,h,sum_add_distrib,add_right_comm]

/-- Testing one representative for each possible projection of an offset
onto the selected positions suffices even when the parity uses other bits. -/
theorem representatives (P : Finset I) (J : List I) (g : List Bit → Bit)
    (X Y : Finset A → B → I → Bit)
    (hx : ∀ b i, Low d (fun S => X S b i))
    (hy : ∀ b i, Low d (fun S => Y S b i))
    (chosen : B → Prop)
    (span : ∀ b, ∃ (r : B) (v : I → Bit), chosen r ∧ (∀ i ∈ J, v i = 0) ∧
      (∀ T i, X T b i = X T r i + v i) ∧ (∀ T i, Y T b i = Y T r i + v i))
    (test : ∀ S : Finset A, S.card ≤ d + max 1 J.length*d →
      ∀ r, chosen r → X S r ≠ Y S r → answer P J g (X S r) ≠ answer P J g (Y S r)) :
    ∀ S b, X S b ≠ Y S b → answer P J g (X S b) ≠ answer P J g (Y S b) := by
  apply separates P J g X Y hx hy
  intro T h b live
  obtain ⟨r,v,hr,hv,l,r'⟩ := span b
  rw [funext (l T),funext (r' T)] at live ⊢
  rw [shifted P J g _ _ hv,shifted P J g _ _ hv]
  intro same
  refine test T h r hr ?_ (add_right_cancel same)
  intro eq
  apply live
  rw [eq]

end LightSections

#print axioms LightSections.representatives
#print axioms LightSections.Low.table
#print axioms LightSections.separates
