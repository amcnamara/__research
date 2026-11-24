import PhysicalPnp.HistoryWriterLogicalCorrect
import Mathlib.Tactic.FinCases

/-! Rule 90 as a physical test of treating possible boundary states
independently. A single optional witness bit supplies exactly the initial
site uncertainty. Independent-site propagation admits an impossible
accepting verdict at arbitrarily late deadlines. -/
namespace PhysicalPnp.HistoryBoundaryCorrelations

def xorRule : Rule Bool := fun l _ r => l ^^ r
def possibleRule : Rule Bool := fun l _ r => l || r

private theorem evolution_add (R : Rule S) (row : ℤ → S) (a b : ℕ) :
    evolve R row (a+b) = evolve R (evolve R row a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (tickLine R) ih

/-- At a power-of-two deadline the exact XOR state depends on only the
two initial endpoints of the entire light cone, at distance 2^k. -/
theorem endpoints (row : ℤ → Bool) (k : ℕ) (i : ℤ) :
    evolve xorRule row (2^k) i = (row (i-(2:ℤ)^k) ^^ row (i+(2:ℤ)^k)) := by
  induction k generalizing row i with
  | zero => rfl
  | succ k ih =>
    rw [show (2:ℕ)^(k+1)=2^k+2^k by rw [pow_succ,Nat.mul_two],evolution_add,ih,ih,ih]
    let r := (2:ℤ)^k
    have left : i-r-r = i-(2:ℤ)^(k+1) := by dsimp [r]; ring
    have right : i+r+r = i+(2:ℤ)^(k+1) := by dsimp [r]; ring
    rw [left,right,sub_add_cancel,add_sub_cancel_right]
    cases row (i-(2:ℤ)^(k+1)) <;> cases row i <;> cases row (i+(2:ℤ)^(k+1)) <;> rfl

def allows (uncertain b : Bool) : Prop := b=false ∨ uncertain=true

/-- Exact one-tick rule on two independent input ranges, each either
{0} or {0,1}. The middle cell is unused in both updates. -/
theorem independent_step (l r b : Bool) :
    (∃ a c, allows l a ∧ allows r c ∧ (a ^^ c)=b) ↔ allows (l||r) b := by
  unfold allows
  cases l <;> cases r <;> cases b <;> decide

def seed (i : ℤ) : Bool := decide (i=2)

private theorem returns (row : ℤ → Bool) (t : ℕ) (i : ℤ) (on : evolve possibleRule row t i=true) :
    evolve possibleRule row (t+2) i = true := by
  simp [evolve,tickLine,possibleRule,on]

theorem possible_even (m : ℕ) : evolve possibleRule seed (2*m+2) 0 = true := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)+2=(2*m+2)+2 by omega]
    exact returns seed (2*m+2) 0 ih

def device : LocalDevice where
  State := Bool
  load _ m := match m with | .bit b => b | _ => false
  tick := xorRule
  read := id
  quiescent := rfl

def labels : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i=1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem loaded (z : Word) (hz : z.length≤1) (i : ℤ) :
    Verification.loadPair device [false] z i = (seed i && z.head?.getD false) := by
  cases i with
  | negSucc j => simp [Verification.loadPair,layout,device,seed]
  | ofNat j =>
    by_cases past : 3 ≤ j
    · have bound : (([false].map Mark.bit ++ [Mark.delimiter]) ++ z.map Mark.bit).length ≤ j := by
        simp; omega
      have ne : (j:ℤ) ≠ 2 := by omega
      have beyond : (Mark.bit false :: Mark.delimiter :: z.map Mark.bit)[j]? = none :=
        List.getElem?_eq_none (by simpa using bound)
      simp [Verification.loadPair,layout,device,seed,ne,not_lt.mpr (Int.natCast_nonneg j),beyond]
    · have pos : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases pos with rfl|rfl|rfl <;> cases z <;> simp [Verification.loadPair,layout,device,seed]

theorem exact_initial_ranges (i : ℤ) (b : Bool) :
    (∃ z : Word, z.length≤1 ∧ Verification.loadPair device [false] z i=b) ↔ allows (seed i) b := by
  constructor
  · rintro ⟨z,short,rfl⟩
    rw [loaded z short]
    cases seed i <;> simp [allows]
  · rintro (rfl | h)
    · exact ⟨[],by decide,by rw [loaded [] (by decide)]; simp⟩
    · exact ⟨[b],by simp,by rw [loaded [b] (by simp),h]; simp⟩

def file (k : ℕ) := HistoryWriter.Logical.file device labels [false] 1 (2^k) (2^k-2)

/-- The ordinary parser's SAT answer is no, while independent propagation
from the exact possible initial states continues to report yes possible. -/
theorem false_positive (k : ℕ) (large : 2≤k) :
    HistoryCNF.binarySATLanguage (file k) = false ∧ evolve possibleRule seed (2^k) 0 = true := by
  have far : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<2) large
  have dist : 4 ≤ (2:ℤ)^k := by exact_mod_cast far
  constructor
  · apply Bool.eq_false_iff.mpr
    intro sat
    rw [HistoryCNF.binarySATLanguage_correct,file,HistoryWriter.Logical.sat_iff _ _ _ _ _ _ (by simp; omega),
      HistoryCNF.encode_sat_iff] at sat
    obtain ⟨z,short,yes⟩ := sat
    change evolve xorRule (Verification.loadPair device [false] z) (2^k) 0=true at yes
    rw [endpoints,loaded z short,loaded z short] at yes
    have left : seed (0-(2:ℤ)^k)=false := decide_eq_false (by omega)
    have right : seed (0+(2:ℤ)^k)=false := decide_eq_false (by omega)
    simp only [left,right,Bool.false_and,Bool.false_xor,Bool.false_eq_true] at yes
  · obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    have pos : 0 < (2:ℕ)^(j+1) := pow_pos (by decide) _
    convert possible_even (2^(j+1)-1) using 2
    rw [pow_succ]; omega

end PhysicalPnp.HistoryBoundaryCorrelations
