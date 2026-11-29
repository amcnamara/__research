import PauliSocketEqualPairs

namespace PauliSocket
open PauliBank

noncomputable def status (a : ℝ) (i : Bin) := countWeight ((1+a)/2) ((1-a)/2) i
noncomputable def bank (f : Bin → Bin → ℝ) (x y : ℝ) :=
  ∑ i : Bin, status x i * ∑ j : Bin, status y j * f i j
noncomputable def shared (f : Bin → Bin → ℝ) (x y : ℝ) :=
  (bank f x y + bank f (-x) (-y))/2
noncomputable def tilt := shared trueCell

theorem status_nonneg {a : ℝ} (h : |a|≤1) (i : Bin) : 0 ≤ status a i := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  unfold status countWeight
  have ha : 0 ≤ (1+a)/2 := by linarith
  have hb : 0 ≤ (1-a)/2 := by linarith
  positivity

theorem status_total (a : ℝ) : ∑ i : Bin, status a i = 1 := by
  unfold status
  rw [show (1-a)/2=1-(1+a)/2 by ring]
  exact countWeight_total _

theorem bank_const (v x y : ℝ) : bank (fun _ _ => v) x y=v := by
  simp only [bank,←Finset.sum_mul,status_total,one_mul]

theorem bank_sub (f g : Bin → Bin → ℝ) (x y : ℝ) :
    bank (fun i j => f i j-g i j) x y = bank f x y-bank g x y := by
  simp [bank,mul_sub,Finset.sum_sub_distrib]

theorem bank_mono {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) {f g : Bin → Bin → ℝ}
    (h : ∀ i j, f i j≤g i j) : bank f x y≤bank g x y := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (status_nonneg hx i)
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (h i j) (status_nonneg hy j)

theorem shared_flip (f : Bin → Bin → ℝ) (x y : ℝ) : shared f (-x) (-y)=shared f x y := by
  simp [shared,add_comm]

theorem bank_swap (f : Bin → Bin → ℝ) (sym : ∀ i j, f i j=f j i) (x y : ℝ) :
    bank f x y=bank f y x := by
  simp only [bank,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [sym i j]
  ring

theorem cap_symmetric (m n : Bin) : capCell m n=capCell n m := by
  have same : weight m n = weight n m := by
    unfold weight
    rw [Nat.add_comm m.val n.val,Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    simp only [falseCount,Nat.add_comm m.val n.val,Nat.add_comm i j,
      min_comm i j,Nat.mul_comm (m.val.choose i) (n.val.choose j)]
  simp only [capCell,same]

theorem shared_cap_swap (x y : ℝ) : shared capCell x y=shared capCell y x := by
  unfold shared
  rw [bank_swap capCell cap_symmetric x y,bank_swap capCell cap_symmetric (-x) (-y)]

theorem bounded_true (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    tilt x y ≤ shared capCell x y := by
  have b {a b : ℝ} (ha : |a|≤1) (hb : |b|≤1) :=
    bank_mono ha hb (fun i j => sub_nonneg.mp (cell_error i j).1)
  have b1 := b hx hy
  unfold tilt shared
  linarith only [b1, b (a:= -x) (b:= -y) (by simpa) (by simpa)]

theorem bank_zero (f : Bin → Bin → ℝ) : shared f 0 0=bank f 0 0 := by
  simp only [shared,neg_zero]
  ring

/-- Conditional on m equal pairs on the left and n on the right, fair orientations give i,j
doubly false pairs. The other 30-m-n pairs each supply one false bit. -/
theorem enumerated_cell (m n : Bin) :
    trueCell m n =
    (∑ i ∈ Finset.range (m.val+1), ∑ j ∈ Finset.range (n.val+1),
       (Nat.choose m.val i:ℝ)*Nat.choose n.val j*
        (z^min i j * u^(30-(m.val+n.val)+2*(i+j))/u^30))/(2:ℝ)^(m.val+n.val) := rfl

#print axioms PauliSocket.enumerated_cell
end PauliSocket
