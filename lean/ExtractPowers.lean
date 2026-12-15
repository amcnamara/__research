import ExtractPublicSearch

/-! Match the supplied history to the odd-power tag. The extractor needs
no field algorithm. The first component and every block are checked by
their actual bit positions, including zero extension and the special
degree at length three. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Odd
open Schedule Source

variable {n : ℕ}

def pad (x : Bits n) (i : Fin (fieldSize n)) : Bit :=
  if h : i.val < n then x ⟨i.val,h⟩ else 0

theorem wide (n : ℕ) : n ≤ fieldSize n := by
  unfold fieldSize
  split; omega; exact ceil_le _

theorem nonzero (n : ℕ) : 0 < fieldSize n := by
  unfold fieldSize nextPower
  split <;> positivity

abbrev Multiplication :=
  ∀ n, Bits (fieldSize n) → Bits (fieldSize n) → Bits (fieldSize n)

variable (u : Multiplication)

def iterate (x : Bits n) : ℕ → Bits (fieldSize n)
  | 0 => pad x
  | t+1 => u n (iterate x t) (u n (pad x) (pad x))

def label (n : ℕ) (x : Bits n) (j : Fin (widthTag n)) : Bit :=
  if j.val = 0 then 1 else
    iterate u x ((j.val-1)/fieldSize n)
      ⟨(j.val-1)%fieldSize n,Nat.mod_lt _ (nonzero n)⟩

def address (t : Fin (tagTerms n)) (j : Fin (fieldSize n)) : Fin (widthTag n) :=
  ⟨1 + t.val * fieldSize n + j.val,by
    have h := Nat.mul_le_mul_right (fieldSize n) (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at h
    unfold widthTag
    omega⟩

theorem block (x : Bits n) (t : Fin (tagTerms n)) (j : Fin (fieldSize n)) :
    label u n x (address t j) = iterate u x t.val j := by
  have hv : (address t j).val - 1 = j.val + fieldSize n*t.val := by
    unfold address; dsimp only; rw [Nat.mul_comm]; omega
  have hz : (address t j).val ≠ 0 := by unfold address; dsimp only; omega
  unfold label
  simp only [if_neg hz,hv,Nat.add_mul_div_left _ _ (nonzero n),Nat.div_eq_of_lt j.isLt,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

theorem first_power (x : Bits n) (i : Fin n) : label u n x (slot i) = x i := by
  have hi : i.val < fieldSize n := lt_of_lt_of_le i.isLt (wide n)
  simp [label,slot,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,iterate,pad,i.isLt]

def tag : Tag := ⟨label u,fun _ => first_power u⟩

theorem start (x : Bits n) : (tag u).label n x ⟨0,by unfold widthTag; omega⟩ = 1 := by
  simp [tag,label]

/-- Express the represented powers for any basis and multiplication.
The target monoid can be the intended field with its multiplication. -/
theorem powers {G : Type} [Monoid G] (ρ : Bits (fieldSize n) → G)
    (hu : ∀ x y, ρ (u n x y) = ρ x * ρ y) (x : Bits n) (t : ℕ) :
    ρ (iterate u x t) = ρ (pad x) ^ (2*t+1) := by
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    rw [iterate,hu,hu,ih,show 2*(t+1)+1 = 2*t+1+2 by omega,pow_add _ (2*t+1) 2,pow_two]

theorem power_at {G : Type} [Monoid G] (ρ : Bits (fieldSize n) → G)
    (hu : ∀ x y, ρ (u n x y) = ρ x * ρ y) (x : Bits n) (t : Fin (tagTerms n)) :
    ρ (fun j => (tag u).label n x (address t j)) = ρ (pad x) ^ (2*t.val+1) := by
  simp only [tag,block]
  exact powers u ρ hu x t.val

#print axioms power_at

theorem address_cover (a : Fin (widthTag n)) (ha : 0 < a.val) :
    ∃ t j, address (n := n) t j = a := by
  have h : a.val - 1 < tagTerms n * fieldSize n := by
    have := a.isLt
    unfold widthTag at this
    omega
  refine ⟨⟨_,(Nat.div_lt_iff_lt_mul (nonzero n)).mpr h⟩,
    ⟨_,Nat.mod_lt (a.val-1) (nonzero n)⟩,Fin.ext ?_⟩
  dsimp only [address]
  rw [Nat.mul_comm]
  have := Nat.mod_add_div (a.val-1) (fieldSize n)
  omega

open Loop Circuit

theorem at_published_tag (C : Machine.Code) (c : ℕ) (D B : ℕ → ℕ)
    (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n) (hd : Poly D) (hb : Poly B) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Safe T ∧
      ∀ v : Multiplication, Ordinary (Print.reader C) (tag v) c D B → Complete T := by
  obtain ⟨T,d,ht,hs,h⟩ := verifiedSearch C c D B hp hd hb
  exact ⟨T,d,ht,hs,fun v => h (tag v)⟩

#print axioms address_cover
#print axioms at_published_tag

end Odd
end
end PublicExtraction
