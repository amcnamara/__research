import ExtractActivationIndex

/-! Pin numbers in the printed question. The two width indices are
little endian. Within a row the affine constant is the first bit. All
rows, including unused ones, precede the mask, polarity and trial. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


namespace Print

def w (n : ℕ) := Nat.clog 2 (n+2)
def maskBase (n : ℕ) := 2*w n + (q n - 1)*(n+1)
def lastPin (n : ℕ) := maskBase n + widthTag n
def answer (n : ℕ) := lastPin n + 1

def line (P : Query) (i : ℕ) : Bit :=
  let j := i - 2*w P.N
  let row := j / (P.N+1)
  let col := j % (P.N+1)
  if i<w P.N then mark (P.seed.1.1.val.testBit i = true)
  else if i<2*w P.N then mark (P.seed.1.2.val.testBit (i-w P.N) = true)
  else if i<maskBase P.N then
    if col=0 then Machine.data P 11 row 0 0 else Machine.data P 12 row (col-1) 0
  else if i<lastPin P.N then Machine.data P 13 (i-maskBase P.N) 0 0
  else if i=lastPin P.N then P.polarity else 0

def trial (P : Query) (b : Bit) (i : ℕ) : Bit :=
  if i=answer P.N then b else line P i

theorem trial_pin (P : Query) (b : Bit) {i : ℕ} (hi : i < answer P.N) :
    trial P b i = line P i := if_neg hi.ne

theorem trial_answer (P : Query) (b : Bit) : trial P b (answer P.N) = b := if_pos rfl

theorem first_header (P : Query) (i : Fin (w P.N)) :
    line P i.val = unpack (w P.N) P.seed.1.1.val i := by
  simp [line,i.isLt,unpack,mark]

theorem second_header (P : Query) (i : Fin (w P.N)) :
    line P (w P.N+i.val) = unpack (w P.N) P.seed.1.2.val i := by
  simp [line,show w P.N+i.val<2*w P.N by omega,unpack,mark]

theorem at_row (P : Query) (i : Fin (q P.N-1)) (c : Fin (P.N+1)) :
    line P (2*w P.N + i.val*(P.N+1) + c.val) =
      if c.val=0 then Machine.data P 11 i.val 0 0
      else Machine.data P 12 i.val (c.val-1) 0 := by
  let r := 2*w P.N + i.val*(P.N+1)+c.val
  have hl : ¬r < 2*w P.N := by unfold r; omega
  have hh : r < maskBase P.N := by
    have t := Nat.mul_le_mul_right (P.N+1) (show i.val+1 ≤ q P.N-1 from i.isLt)
    rw [add_mul,one_mul] at t
    unfold r maskBase; omega
  have h : r-2*w P.N = c.val + (P.N+1)*i.val := by
    rw [mul_comm (P.N+1)]; unfold r; omega
  change line P r = _
  simp only [line,show ¬r<w P.N by omega,hl,hh,h,if_false,if_true]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.isLt,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt c.isLt,zero_add]

theorem at_constant (P : Query) (i : Fin (q P.N-1)) :
    line P (2*w P.N + i.val*(P.N+1)) = P.seed.2.1 i := by
  simpa [Machine.data,i.isLt] using at_row P i 0

theorem at_slope (P : Query) (i : Fin (q P.N-1)) (j : Fin P.N) :
    line P (2*w P.N + i.val*(P.N+1)+j.succ.val) = P.seed.2.2 j i := by
  simpa [Machine.data,i.isLt,j.isLt] using at_row P i j.succ

theorem at_mask (P : Query) (i : Fin (widthTag P.N)) :
    line P (maskBase P.N+i.val) = P.mask i := by
  have h : 2*w P.N ≤ maskBase P.N := Nat.le_add_right _ _
  simp [line,not_lt.mpr (by omega : w P.N ≤ maskBase P.N+i.val),
    not_lt.mpr (by omega : 2*w P.N ≤ maskBase P.N+i.val),
    show maskBase P.N+i.val < lastPin P.N by unfold lastPin; omega,
    Machine.data,i.isLt]
  rfl

theorem at_polarity (P : Query) : line P (lastPin P.N) = P.polarity := by
  have h : 2*w P.N ≤ maskBase P.N := Nat.le_add_right _ _
  have e : maskBase P.N ≤ lastPin P.N := Nat.le_add_right _ _
  simp [line,not_lt.mpr (by omega : w P.N ≤ lastPin P.N),
    not_lt.mpr (h.trans e),not_lt.mpr e]

end Print
#print axioms Print.at_row

namespace Print
variable {n : ℕ}
abbrev Draw (n : ℕ) := History n × Mask n × Bit

def pins (F : Form (Fin n)) (t : Draw n) : Bits (answer n) :=
  fun i => line (question F t.1 t.2.1 t.2.2) i.val

theorem pin_inj (F : Form (Fin n)) : Function.Injective (pins F) := by
  intro u v h
  let A := question F u.1 u.2.1 u.2.2
  let B := question F v.1 v.2.1 v.2.2
  have hline (i : ℕ) (hi : i < answer n) : line A i = line B i := congrFun h ⟨i,hi⟩
  have h1 : 2*w n ≤ maskBase n := Nat.le_add_right _ _
  have h2 : maskBase n ≤ lastPin n := Nat.le_add_right _ _
  have h3 : lastPin n < answer n := Nat.lt_succ_self _
  have hr (i : Fin (q n-1)) : 2*w n+i.val*(n+1)+(n+1) ≤ maskBase n := by
    have t := Nat.mul_le_mul_right (n+1) (show i.val+1 ≤ q n-1 from i.isLt)
    rw [add_mul,one_mul] at t
    unfold maskBase
    omega
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · apply (digits (w n)).symm.injective
    rw [digits_inverse,digits_inverse]
    funext i
    exact (first_header A i).symm.trans ((hline i.val (by omega)).trans (first_header B i))
  · apply (digits (w n)).symm.injective
    rw [digits_inverse,digits_inverse]
    funext i
    exact (second_header A i).symm.trans
      ((hline (w n + i.val) (by omega)).trans (second_header B i))
  · funext i
    have := hr i
    exact (at_constant A i).symm.trans
      ((hline (2*w n+i.val*(n+1)) (by omega)).trans (at_constant B i))
  · funext j i
    have := hr i
    exact (at_slope A i j).symm.trans
      ((hline (2*w n+i.val*(n+1)+j.succ.val) (by omega)).trans (at_slope B i j))
  · funext i
    have hi : maskBase n+i.val < lastPin n := Nat.add_lt_add_left i.isLt _
    exact (at_mask A i).symm.trans ((hline _ (hi.trans h3)).trans (at_mask B i))
  · exact (at_polarity A).symm.trans ((hline _ h3).trans (at_polarity B))

def drawTape (n : ℕ) : Layout (Draw n) :=
  Layout.pair (Layout.history n) (Layout.pair (Layout.word _) Layout.scalar)

theorem pin_equiv (F : Form (Fin n)) : Function.Bijective (pins F) := by
  have h : (drawTape n).length = answer n := by
    change (w n+w n)+((q n-1)+n*(q n-1))+(widthTag n+1) = _
    unfold answer lastPin maskBase
    ring
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨pin_inj F,?_⟩
  rw [← h]
  exact Fintype.card_congr (drawTape n).parse.symm

theorem pin_uniform (F : Form (Fin n)) (f : Bits (answer n) → ℝ) :
    (𝔼 t : Draw n, f (pins F t)) = 𝔼 y, f y :=
  Fintype.expect_equiv (Equiv.ofBijective _ (pin_equiv F)) _ _ fun _ => rfl
end Print

#print axioms Print.pin_uniform

end Loop
end
end PublicExtraction
