import PhysicalPnp.ClauseWalshCharacters
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! For uniformly random anchor bits, affine Boolean parities have all four
joint outcomes equally often exactly when their two mask vectors are
nonzero and distinct. Diagonal readings also test each individual site. -/
namespace PhysicalPnp.PairShareDensity

open ClauseWalsh (parity character character_trace orthogonal)
open CubicEncoding (sign)

abbrev Anchor (k : ℕ) := Fin k→Bool
abbrev Mask (k : ℕ) := Finset (Fin k)

def bit (s : Mask k) (offset : Bool) (r : Anchor k) : Bool := offset ^^ parity s r

def oneCount (s : Mask k) (offset a : Bool) : ℕ :=
  ∑r : Anchor k,if bit s offset r=a then 1 else 0

def pairCount (s t : Mask k) (u v a b : Bool) : ℕ :=
  ∑r : Anchor k,if bit s u r=a ∧ bit t v r=b then 1 else 0

/-- The sign of a requested output after removing its fixed offset. -/
private def phase (u a : Bool) : ℤ := sign (u ^^ a)

private theorem one_indicator (s : Mask k) (u a : Bool) (r : Anchor k) :
    (if bit s u r=a then (2:ℤ) else 0)=1+phase u a*character s r := by
  cases u <;> cases a <;> cases h : parity s r <;> simp [bit,phase,character,sign,h]

private theorem two_indicator (s t : Mask k) (u v a b : Bool) (r : Anchor k) :
    4*(if bit s u r=a ∧ bit t v r=b then (1:ℤ) else 0)=
      1+phase u a*character s r+phase v b*character t r+phase u a*phase v b*(character s r*character t r) := by
  have cross : 4*(if bit s u r=a ∧ bit t v r=b then (1:ℤ) else 0)=
      (if bit s u r=a then (2:ℤ) else 0)*(if bit t v r=b then (2:ℤ) else 0) := by
    by_cases l : bit s u r=a <;> by_cases h : bit t v r=b <;> norm_num [l,h]
  rw [cross,one_indicator,one_indicator]
  ring

theorem balanced (s : Mask k) (nonempty : s≠∅) (u a : Bool) : 2*oneCount s u a=2^k := by
  have sum : 2*(oneCount s u a:ℤ)=∑r : Anchor k,(1+phase u a*character s r) := by
    simp only [oneCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [←one_indicator]
    split <;> norm_num
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,character_trace,if_neg nonempty,mul_zero,add_zero] at sum
  have counted : (2:ℤ)*(oneCount s u a:ℤ)=2^k := by simpa [Fintype.card_fun] using sum
  exact_mod_cast counted

theorem four_count (s t : Mask k) (hs : s≠∅) (ht : t≠∅) (different : s≠t) (u v a b : Bool) :
    4*pairCount s t u v a b=2^k := by
  have sum : 4*(pairCount s t u v a b:ℤ)=∑r : Anchor k,
      (1+phase u a*character s r+phase v b*character t r+phase u a*phase v b*(character s r*character t r)) := by
    simp only [pairCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _=>two_indicator s t u v a b r)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,character_trace,orthogonal,if_neg hs,if_neg ht,
    if_neg different,mul_zero,add_zero] at sum
  have counted : (4:ℤ)*(pairCount s t u v a b:ℤ)=2^k := by simpa [Fintype.card_fun] using sum
  exact_mod_cast counted

theorem pairCount_card (s t : Mask k) (u v a b : Bool) : pairCount s t u v a b=
    (Finset.univ.filter (fun r : Anchor k=>bit s u r=a ∧ bit t v r=b)).card := by simp [pairCount]

def frequency (masks : V→Mask k) (offset : V→Bool) (i j : V) (a b : Bool) : ℚ :=
  (pairCount (masks i) (masks j) (offset i) (offset j) a b:ℚ)/(2:ℚ)^k

def Flat [DecidableEq V] (masks : V→Mask k) (offset : V→Bool) : Prop :=
  ∀i j a b,frequency masks offset i j a b=if i=j then (if a=b then 1/2 else 0) else 1/4

private theorem diagonal (s : Mask k) (u a b : Bool) :
    pairCount s s u u a b=if a=b then oneCount s u a else 0 := by
  by_cases same : a=b
  · subst b
    simp [pairCount,oneCount]
  · have miss (r : Anchor k) : ¬(bit s u r=a ∧ bit s u r=b) := fun h=>same (h.1.symm.trans h.2)
    simp [pairCount,same,miss]

private theorem forced (u : Bool) : oneCount (∅ : Mask k) u (!u)=0 := by
  cases u <;> simp [oneCount,bit]

private theorem forbidden (s : Mask k) (u v : Bool) : pairCount s s u v u (!v)=0 := by
  have miss (r : Anchor k) : ¬(bit s u r=u ∧ bit s v r=(!v)) := by
    cases u <;> cases v <;> cases h : parity s r <;> simp [bit,h]
  simp [pairCount,miss]

theorem flat_iff [DecidableEq V] (masks : V→Mask k) (offset : V→Bool) :
    Flat masks offset ↔ (∀i,masks i≠∅) ∧ Function.Injective masks := by
  constructor
  · intro all
    constructor
    · intro i h
      have value := all i i (!(offset i)) (!(offset i))
      rw [frequency,h,diagonal,if_pos rfl,forced] at value
      norm_num at value
    · intro i j equal
      by_cases h : i=j
      · exact h
      · exfalso
        have value := all i j (offset i) (!(offset j))
        rw [frequency,equal,forbidden,if_neg h] at value
        norm_num at value
  · rintro ⟨nonempty,injective⟩ i j a b
    unfold frequency
    have pos : (2:ℚ)^k≠0 := by positivity
    by_cases same : i=j
    · subst j
      rw [if_pos (Eq.refl i),diagonal]
      by_cases row : a=b
      · rw [if_pos row,if_pos row]
        have count : (2:ℚ)*(oneCount (masks i) (offset i) a:ℚ)=2^k := by
          exact_mod_cast balanced (masks i) (nonempty i) (offset i) a
        apply (div_eq_iff pos).mpr
        linarith
      · simp [row]
    · rw [if_neg same]
      have count : (4:ℚ)*(pairCount (masks i) (masks j) (offset i) (offset j) a b:ℚ)=2^k := by
        exact_mod_cast four_count _ _ (nonempty i) (nonempty j) (fun eq=>same (injective eq)) (offset i) (offset j) a b
      apply (div_eq_iff pos).mpr
      linarith

end PhysicalPnp.PairShareDensity
