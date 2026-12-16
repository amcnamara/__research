import PublicModularAgreement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold

/-! Character separation, per-block support and the cost of centering
at a modal exponent. The field may have a different characteristic for
each reader. No product distribution on the agreement set is assumed. -/
namespace CenteringPublicCharacters
open PublicModularAgreement Finset Submodule
variable {K G X : Type} [Field K] [AddCommGroup G]

/-- Separation on the given input subset implies full rank, even when
it is very far from a product. -/
theorem fullSpan [Fintype X] (χ : G → X → K)
    (mul : ∀ a b, χ (a+b) = χ a * χ b) (one : χ 0 = 1)
    (sep : ∀ x y : X, x ≠ y → ∃ a, χ a x ≠ χ a y) :
    span K (Set.range χ) = ⊤ := by
  classical
  let V := span K (Set.range χ)
  have base (a : G) : χ a ∈ V := subset_span (Set.mem_range_self a)
  have unit : (1 : X → K) ∈ V := one ▸ base 0
  have shift (a : G) (f : X → K) (hf : f ∈ V) : χ a * f ∈ V := by
    change f ∈ span K (Set.range χ) at hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨c, rfl⟩ := h
      rw [← mul]
      exact base _
    | zero => simp
    | add _ _ _ _ ih jh => rw [mul_add]; exact V.add_mem ih jh
    | smul r _ _ ih => rw [mul_smul_comm]; exact V.smul_mem r ih
  have isolate (x : X) (S : Finset X) (hx : x ∉ S) :
      ∃ f ∈ V, f x = 1 ∧ ∀ y ∈ S, f y = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, unit, rfl, by simp⟩
    | @insert y S _ ih =>
      simp only [mem_insert, not_or] at hx
      obtain ⟨f, hf, atx, old⟩ := ih hx.2
      obtain ⟨a, ha⟩ := sep x y hx.1
      refine ⟨(χ a x - χ a y)⁻¹ • (χ a * f - χ a y • f),
        V.smul_mem _ (V.sub_mem (shift _ _ hf) (V.smul_mem _ hf)), ?_, ?_⟩
      · simp [atx, inv_mul_cancel₀ (sub_ne_zero.mpr ha)]
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · simp
      simp [old z h]
  have singleton (x : X) : (fun y => if x = y then (1:K) else 0) ∈ V := by
    obtain ⟨f, hf, atx, old⟩ := isolate x (univ.erase x) (by simp)
    have eq : f = fun y => if x = y then 1 else 0 := by
      funext y
      by_cases h : x = y
      · subst y; simp [atx]
      simpa [h] using old y (by simp [Ne.symm h])
    exact eq ▸ hf
  apply top_unique
  intro f _
  have eq : f = ∑ x, f x • (fun y => if x = y then (1:K) else 0) := by
    funext y
    simp [sum_apply]
  exact eq.symm ▸ (show (∑ x, f x • (fun y => if x = y then (1:K) else 0)) ∈ V
    from V.sum_mem fun x _ => V.smul_mem _ (singleton x))

variable {Γ : Type} [AddCommGroup Γ] [DecidableEq Γ]
variable {t n : ℕ}

abbrev Grid (Γ : Type) (t n : ℕ) := Fin t → Fin n → Γ

def weight (u : Fin n → Γ) := (univ.filter fun j => u j ≠ 0).card
def degree (a : Grid Γ t n) := univ.sup fun i => weight (a i)
def freq (a : Fin n → Γ) (z : Γ) := (univ.filter fun j => a j = z).card
def shadow (Γ : Type) [Fintype Γ] [AddCommGroup Γ] [DecidableEq Γ] (n h : ℕ) :=
  (univ : Finset (Fin n → Γ)).filter fun v => ∀ z, freq v z ≤ freq v 0 + 2*h

theorem weight_le_degree (a : Grid Γ t n) (i : Fin t) :
    weight (a i) ≤ degree a := Finset.le_sup (f := fun j => weight (a j)) (mem_univ i)

theorem subadd (a b : Grid Γ t n) : degree (a+b) ≤ degree a + degree b := by
  apply Finset.sup_le_iff.mpr
  intro i _
  refine le_trans ?_ (Nat.add_le_add (weight_le_degree a i) (weight_le_degree b i))
  unfold weight
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro j h
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at *
  by_cases y : a i j = 0
  · exact Or.inr (by simpa [y] using h)
  exact Or.inl y

/-- Modifying a row changes any one frequency by at most its support. -/
theorem shiftFreq (a c : Fin n → Γ) (z : Γ) :
    freq (a+c) z ≤ freq a z + weight c ∧ freq a z ≤ freq (a+c) z + weight c := by
  unfold freq weight
  constructor <;> refine le_trans (card_le_card ?_) (card_union_le _ _)
  all_goals
    intro j h
    simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at *
    by_cases hh : c j = 0
    · exact Or.inl (by simpa [hh] using h)
    exact Or.inr hh

def flat (u : Fin t → Γ) : Grid Γ t n := fun i _ => u i

variable [Fintype Γ]

theorem center (a : Grid Γ t n) (h : ℕ) :
    ∃ u : Fin t → Γ, ∀ c : Grid Γ t n, degree c ≤ h →
      ∀ i, (a - flat (n := n) u + c) i ∈ shadow Γ n h := by
  choose u _ top using fun i => exists_max_image univ (freq (a i)) univ_nonempty
  refine ⟨u, ?_⟩
  intro c hc i
  apply mem_filter.mpr
  refine ⟨mem_univ _, fun z => ?_⟩
  have old (y : Γ) : freq ((a - flat (n := n) u) i) y = freq (a i) (y+u i) := by
    simp [freq, flat, sub_eq_iff_eq_add]
  have first := (shiftFreq ((a - flat (n := n) u) i) (c i) z).1
  have second := (shiftFreq ((a - flat (n := n) u) i) (c i) 0).2
  rw [old] at first
  rw [old, zero_add] at second
  have best := top i (z + u i) (mem_univ _)
  have wt := (weight_le_degree c i).trans hc
  rw [Pi.add_apply]
  omega

theorem count [Fintype X] (χ : Grid Γ t n → X → K)
    (mul : ∀ a b, χ (a+b) = χ a * χ b) (one : χ 0 = 1)
    (sep : ∀ x y : X, x ≠ y → ∃ a, χ a x ≠ χ a y)
    (d : ℕ) (Y : X → Word t) (P : Word t → Fin t → X → K)
    (low : ∀ z i, P z i ∈ span K (χ '' {g | degree g ≤ d}))
    (ok : ∀ z i x, (∀ j, j < i → Y x j = z j) →
      P z i x = if Y x i = z i then 1 else 0)
    (sums : ∀ u : Fin t → Γ, ∃ w : Word t → K, ∀ x, χ (flat u) x = w (Y x)) :
    Fintype.card X ≤ (shadow Γ n (t*d)).card ^ t := by
  let T := Fintype.piFinset fun _ : Fin t => shadow Γ n (t*d)
  have size : T.card = (shadow Γ n (t*d)).card ^ t := by simp [T]
  rw [← size]
  have zero : degree (0 : Grid Γ t n) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le_iff.mpr fun _ _ => by simp [weight]
  refine simultaneous χ degree mul (fullSpan χ mul one sep) zero subadd d Y P low ok T ?_
  intro a
  obtain ⟨u, room⟩ := center a (t*d)
  obtain ⟨w, eval⟩ := sums u
  refine ⟨a-flat u, w, ?_, fun c hc => Fintype.mem_piFinset.mpr (room c hc)⟩
  intro x
  rw [← eval x, ← Pi.mul_apply, ← mul, sub_add_cancel]

#print axioms fullSpan
#print axioms subadd
#print axioms shiftFreq
#print axioms center
#print axioms count

end CenteringPublicCharacters
