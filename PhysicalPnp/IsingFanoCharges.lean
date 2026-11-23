import PhysicalPnp.IsingFano
import Mathlib.Data.Int.ModEq

/-! The Fano Gram matrix passes the integer odd-total charge test for every choice of
the 28 integer charges. The physical comparison uses the parity inequalities in
`IsingParityWitness`. The 28-vector frame construction also appears in
[Fickus, Jasper, Mixon and Peterson](https://arxiv.org/abs/1602.03490). -/
namespace PhysicalPnp.IsingFanoCharges

open IsingFano

/-- Gram's identity for the rational table and arbitrary real charges. -/
theorem gram_identity (a : Reading → ℝ) :
    3*(∑ i,∑ j,a i*(gram i j:ℝ)*a j) = ∑ p : Point,(∑ i,a i*(coeff i p:ℝ))^2 := by
  let term (i j : Reading) (p : Point) := a i*(coeff i p:ℝ)*(a j*(coeff j p:ℝ))
  have scaled_real (i j) : 3*(gram i j:ℝ) = ∑ p,(coeff i p:ℝ)*(coeff j p:ℝ) := by
    exact_mod_cast scaled i j
  have entry (i j) : 3*(a i*(gram i j:ℝ)*a j)=∑ p,term i j p := by
    rw [show 3*(a i*(gram i j:ℝ)*a j)=a i*(3*(gram i j:ℝ))*a j by ring,
      scaled_real,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [term]
    ring
  calc _ = ∑ i,∑ j,∑ p,term i j p := by simp only [Finset.mul_sum,entry]
       _ = ∑ i,∑ p,∑ j,term i j p := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
       _ = ∑ p,∑ i,∑ j,term i j p := Finset.sum_comm
       _ = _ := by
         apply Finset.sum_congr rfl
         intro p _
         rw [sq,Finset.sum_mul_sum]

theorem psd (a : Reading → ℝ) : 0≤∑ i,∑ j,a i*(gram i j:ℝ)*a j := by
  have h := gram_identity a
  have pos : 0 ≤ ∑ p : Point,(∑ i,a i*(coeff i p:ℝ))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

theorem form_identity (c : Reading → ℤ) : 3*IsingParityWitness.form c (fun i j => (gram i j:ℝ)) =
    ∑ p : Point, ((∑ i, c i*coeff i p : ℤ):ℝ)^2 := by
  simpa only [IsingParityWitness.form,Int.cast_sum,Int.cast_mul] using gram_identity (fun i => (c i:ℝ))


def chargeAt (c : Reading → ℤ) (p : Point) := ∑ s,c s*coeff s p

def support (c : Reading → ℤ) : Finset Point := Finset.univ.filter (fun p => chargeAt c p % 2=1)

/-- Three binary coordinates of the nonzero point label. -/
def digit (j : Fin 3) (p : Point) : ℤ := if (p.val+1).testBit j.val then 1 else 0

private theorem odd_row : ∀ s : Reading, (∑ p, coeff s p) ≡ 1 [ZMOD 2] := by decide +kernel

private theorem line_parity : ∀ (s : Reading) (j : Fin 3), (∑ p,digit j p*coeff s p) ≡ 0 [ZMOD 2] := by
  decide +kernel

private theorem some_digit : ∀ p : Point, ∃ j : Fin 3,digit j p=1 := by decide +kernel

private theorem sum_congruent (t : Finset α) (f g : α → ℤ) (h : ∀ i,f i ≡ g i [ZMOD 2]) :
    (∑ i ∈ t,f i) ≡ (∑ i ∈ t,g i) [ZMOD 2] := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert i rest fresh ih => simpa only [Finset.sum_insert fresh] using (h i).add ih

private theorem residue (z : ℤ) : (if z%2=1 then 1 else 0) ≡ z [ZMOD 2] := by
  unfold Int.ModEq
  split <;> omega

private theorem transpose (c : Reading → ℤ) (w : Point → ℤ) :
    (∑ p, w p * chargeAt c p) = ∑ s,c s*(∑ p,w p*coeff s p) := by
  simp only [chargeAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem coordinate (c : Reading → ℤ) (w : Point → ℤ) (r : ℤ)
    (rows : ∀ s,(∑ p,w p*coeff s p) ≡ r [ZMOD 2]) :
    (∑ p ∈ support c,w p) ≡ (∑ s,c s*r) [ZMOD 2] := by
  rw [support,Finset.sum_filter]
  have left : (∑ p, if chargeAt c p%2=1 then w p else 0) ≡ (∑ p,w p*chargeAt c p) [ZMOD 2] := by
    apply sum_congruent
    intro p
    simpa only [mul_ite,mul_one,mul_zero] using (residue (chargeAt c p)).mul_left (w p)
  rw [transpose] at left
  exact left.trans (sum_congruent _ _ _ (fun s => (rows s).mul_left (c s)))

/-- The number of odd point charges has the parity of the total input charge. -/
theorem support_parity (c : Reading → ℤ) : ((support c).card:ℤ) ≡ (∑ s,c s) [ZMOD 2] := by
  simpa using coordinate c (fun _ => 1) 1 (fun s => by simpa using odd_row s)

/-- At every binary digit an even number of odd-charge points have that digit set. -/
theorem support_bit (c : Reading → ℤ) (j : Fin 3) : (∑ p ∈ support c,digit j p) ≡ 0 [ZMOD 2] := by
  simpa using coordinate c (digit j) 0 (fun s => line_parity s j)

theorem support_not_single (c : Reading → ℤ) : (support c).card≠1 := by
  intro one
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
  obtain ⟨j,bit⟩ := some_digit p
  have no : ¬((1:ℤ) ≡ 0 [ZMOD 2]) := by decide
  exact no (by simpa [hp,bit] using support_bit c j)

theorem support_three (c : Reading → ℤ) (odd : Odd (∑ s,c s)) : 3≤(support c).card := by
  have parity := (support_parity c).eq
  have charge := Int.odd_iff.mp odd
  have single := support_not_single c
  omega

theorem norm_lower (c : Reading → ℤ) (odd : Odd (∑ s,c s)) : (3:ℤ) ≤ ∑ p,(chargeAt c p)^2 := by
  have term (p : Point) : (if chargeAt c p%2=1 then (1:ℤ) else 0) ≤ (chargeAt c p)^2 := by
    split
    · rename_i h
      have nonzero : chargeAt c p≠0 := by omega
      have positive := sq_pos_of_ne_zero nonzero
      omega
    · exact sq_nonneg _
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun p _ => term p)
  rw [← Finset.sum_filter] at bound
  calc (3:ℤ) ≤ (support c).card := by exact_mod_cast support_three c odd
       _ ≤ _ := by simpa [support] using bound

/-- The table survives every supplied odd-total integer-charge certificate, including charges
of unbounded magnitude or support. The finite checks above cover incidences and labels only. -/
theorem all_odd (c : Reading → ℤ) (odd : Odd (∑ s,c s)) :
    1 ≤ IsingParityWitness.form c (fun i j => (gram i j:ℝ)) := by
  have norm : (3:ℝ) ≤ ∑ p,(chargeAt c p:ℝ)^2 := by exact_mod_cast norm_lower c odd
  have identity := form_identity c
  change 3*IsingParityWitness.form c (fun i j => (gram i j:ℝ)) = ∑ p,(chargeAt c p:ℝ)^2 at identity
  linarith


/-- Lexicographic indexing provides the actual integer table consumed by the metered checker. -/
def number : Reading ≃ Fin 28 := finProdFinEquiv

def input : IsingParityWitness.RationalTable 28 :=
  ⟨3,Vector.ofFn (fun i => Vector.ofFn (fun j =>
    ∑ p,coeff (number.symm i) p*coeff (number.symm j) p))⟩

theorem input_value (i j : Reading) : input.real (number i) (number j) = (gram i j:ℝ) := by
  simp [IsingParityWitness.RationalTable.real,IsingParityWitness.RationalTable.entry,input,gram]

theorem checker_passes (c : Vector ℤ 28) : (IsingParityWitness.reject c input).value=false := by
  apply Bool.eq_false_iff.mpr
  intro rejected
  obtain ⟨_,odd,low⟩ := (IsingParityWitness.reject_iff c input).1 rejected
  let v (i : Reading) := c[(number i).val]
  have total : (∑ i,v i) = ∑ j : Fin 28,c[j.val] := number.sum_comp (fun j => c[j.val])
  have compare : IsingParityWitness.form v (fun i j => (gram i j:ℝ)) =
      IsingParityWitness.form (fun i => c[i.val]) input.real := by
    unfold IsingParityWitness.form
    rw [← number.sum_comp (fun i => ∑ j : Fin 28,(c[i.val]:ℝ)*input.real i j*(c[j.val]:ℝ))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← number.sum_comp (fun j => (c[(number i).val]:ℝ)*input.real (number i) j*(c[j.val]:ℝ))]
    simp only [input_value,v]
  rw [← total] at odd
  rw [← compare] at low
  exact (not_lt_of_ge (all_odd v odd)) low

theorem unit_attained (i : Reading) :
    ∃ c : Reading → ℤ, Odd (∑ j,c j) ∧ IsingParityWitness.form c (fun s t => (gram s t:ℝ))=1 := by
  use fun j => if i=j then 1 else 0
  constructor
  · simp
  · simp [IsingParityWitness.form,ite_mul,mul_ite,diagonal]

example : (IsingParityWitness.reject (Vector.ofFn (fun i : Fin 28 => (i.val:ℤ)^2+37)) input).work=4993 := by decide

end PhysicalPnp.IsingFanoCharges
