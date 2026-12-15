import ExtractMeter

/-! Executable version. Both lengths and delivered bits are list
operations on the literal input. Charge even the unneeded digit scans.
The bound below is in the size of the table, uniformly over coin lists. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false


namespace Loop.Binary
open Source Schedule Machine

open Serial Circuit

variable {v m : ℕ}

def toll (T : SearchCode) (A : Grid) (s : List Bit) : ℕ :=
  let n := A.length
  let r : Frame := ⟨A,s,[]⟩
  (2*n*n+n+1)*lap n + fee T.length ⟨emptyTable n,[],[]⟩ +
    s.length*lap s.length + fee T.live r +
    subtotal (fun i => fee T.digit (r.push i) + lap n) n +
    (2*n+1)*lap n

theorem toll_le (T : SearchCode) (ht : Unary.smallProgram T) (D : Diagram v m)
    (w : Bits (T.coins (spanSize v m))) :
    toll T (grid D.encode) (List.ofFn w) ≤ serialCost T D w := by
  unfold toll serialCost SearchCode.serial
  dsimp only
  rw [grid_length,List.length_ofFn,subtotal_eq]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (lap_le _))
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (lap_le _))
      apply Nat.add_le_add (Nat.mul_le_mul_left _ (lap_le _))
      exact (fee_le _ ht.1 _).trans_eq (by rw [blank])
    · exact (fee_le _ ht.2.1 _).trans_eq (by rw [initial])
  · apply sum_le_sum
    intro i _
    exact Nat.add_le_add ((fee_le _ ht.2.2 _).trans_eq (by rw [Frame.growing,initial])) (lap_le _)

def inputLength (A : Grid) := 2*A.length*A.length

theorem accounted (D : Diagram v m) :
    v+m+2 ≤ inputLength (grid D.encode) := by
  rw [inputLength,grid_length,spanSize]
  nlinarith

def Checked (T : SearchCode) (d : ℕ) :=
  ∀ v m (D : Diagram v m), let A := grid D.encode
    budget T A ≤ (inputLength A)^d ∧
    ∀ s : List Bit, s.length = budget T A →
      toll T A s ≤ (inputLength A)^d ∧
      ∀ y, run T A s = some y → verifies D y

theorem checked {T : SearchCode} {d : ℕ} (ht : Uniform T d) (hs : Safe T) :
    Checked T d := by
  intro v m D
  dsimp only
  have h := Nat.pow_le_pow_left (accounted D) d
  obtain ⟨hc,hb⟩ := ht.2 v m D
  refine ⟨?_,fun s hl => ⟨?_,no_false T hs ht.1 D s hl⟩⟩
  · rw [coin_budget T ht.1]
    exact hc.trans h
  · rw [coin_budget T ht.1] at hl
    obtain ⟨w,rfl⟩ : ∃ w : Bits (T.coins (spanSize v m)), List.ofFn w = s := by
      refine ⟨fun i => s[i.val]'(by rw [hl]; exact i.isLt),?_⟩
      apply List.ext_getElem
      · simp [hl]
      intro i hi hi'
      rw [List.getElem_ofFn]
    exact (toll_le _ ht.1 D w).trans ((hb w).2.1.trans h)

def Recovers (T : SearchCode) :=
  ∀ v m (D : Diagram v m), (∃ x, D.accept x) →
    1/2 ≤ 𝔼 w : Bits (budget T (grid D.encode)), found (run T (grid D.encode) (List.ofFn w))

/-- The family of public histories appears only on the right of the
safety and cost guarantees. No gate set or chosen trial is advice. -/
theorem extraction (C : Code) (c : ℕ) (D B : ℕ → ℕ)
    (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n) (hd : Poly D) (hb : Poly B) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Checked T d ∧
      ∀ u : Odd.Multiplication, Print.Guarantees (Odd.tag u) C c D B → Recovers T := by
  obtain ⟨T,d,ht,hs,h⟩ := Print.extract C c D B hp hd hb
  exact ⟨T,d,ht,checked ht hs,fun u hg _ _ D => half T (h u hg) ht.1 D⟩

#print axioms toll_le
#print axioms checked
#print axioms extraction

end Loop.Binary
end PublicExtraction
