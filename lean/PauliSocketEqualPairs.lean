import PauliBankLiteralRows
import PauliSocketTiltParameters

/-! Group the fair-marginal pair outcomes by equality, then by how many equal pairs are false. -/
namespace PauliSocket
open PauliBank

def falseCount (m n i j : Nat) := 30-(m+n)+2*(i+j)

noncomputable def price (k c : Nat) : ℝ := z^k*u^c/u^30
def priceNum (k c : Nat) := zn^k*un^c*base^30
def priceDen (k c : Nat) := base^k*base^c*un^30
def capped (k c : Nat) := unit*priceNum k c / priceDen k c + 1

theorem price_as_ratio (k c : Nat) :
    price k c = (priceNum k c:ℝ)/(priceDen k c:ℝ) := by
  simp only [price,priceNum,priceDen,z,u,div_pow,Nat.cast_mul,Nat.cast_pow]
  have hb : (base:ℝ)≠0 := by norm_num [base]
  have hu : (un:ℝ)≠0 := by norm_num [un]
  field_simp

theorem price_budget (k c : Nat) :
    price k c ≤ (capped k c:ℝ)/unit ∧ (capped k c:ℝ)/unit ≤ price k c + 1/unit := by
  have d : 0 < priceDen k c := by
    unfold priceDen
    have hb : 0 < base := by decide
    have hu : 0 < un := by decide
    positivity
  have dh : 0 < (priceDen k c:ℝ) := by exact_mod_cast d
  have uh : 0 < (unit:ℝ) := by norm_num [unit]
  have lo : unit*priceNum k c ≤ capped k c * priceDen k c := by
    simpa [capped,Nat.mul_comm (priceDen k c)] using
      (Nat.lt_mul_div_succ (unit*priceNum k c) d).le
  have hi : capped k c * priceDen k c ≤ unit*priceNum k c + priceDen k c := by
    simpa [capped,Nat.add_mul] using Nat.add_le_add_right
      (Nat.div_mul_le_self (unit*priceNum k c) (priceDen k c)) (priceDen k c)
  have lo' : (unit:ℝ)*priceNum k c ≤ (capped k c:ℝ)*priceDen k c := by exact_mod_cast lo
  have hi' : (capped k c:ℝ)*priceDen k c ≤ (unit:ℝ)*priceNum k c+priceDen k c := by exact_mod_cast hi
  rw [price_as_ratio]
  constructor
  · exact (div_le_div_iff₀ dh uh).mpr (by simpa [mul_comm] using lo')
  · calc
      _ ≤ ((unit:ℝ)*priceNum k c+priceDen k c)/((unit:ℝ)*priceDen k c) := by
        apply (div_le_div_iff₀ uh (mul_pos uh dh)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hi' uh.le]
      _ = _ := by field_simp <;> ring

/-- Inner unnormalized binomial count among the equal-status slots in both banks. -/
noncomputable def fiberSum (f : Nat → Nat → ℝ) (m n : Bin) : ℝ :=
  ∑ i ∈ Finset.range (m.val+1), ∑ j ∈ Finset.range (n.val+1),
    (Nat.choose m.val i:ℝ)*(Nat.choose n.val j:ℝ)*f (min i j) (falseCount m n i j)

theorem fiber_mono {f g : Nat → Nat → ℝ} (h : ∀ k c, f k c ≤ g k c) (m n : Bin) :
    fiberSum f m n ≤ fiberSum g m n := by
  unfold fiberSum
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)

theorem fiber_const (v : ℝ) (m n : Bin) :
    fiberSum (fun _ _ => v) m n = (2:ℝ)^(m.val+n.val)*v := by
  unfold fiberSum
  simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul]
  have castSum (s : Nat) : (∑ i ∈ Finset.range (s+1), (Nat.choose s i:ℝ)) = 2^s := by
    exact_mod_cast Nat.sum_range_choose s
  rw [castSum,castSum,pow_add]
  ring

theorem fiber_add (f g : Nat → Nat → ℝ) (m n : Bin) :
    fiberSum (fun k c => f k c+g k c) m n = fiberSum f m n+fiberSum g m n := by
  simp [fiberSum,mul_add,Finset.sum_add_distrib]

def weight (m n : Bin) : Nat :=
  2^(30-(m.val+n.val))*(∑ i ∈ Finset.range (m.val+1), ∑ j ∈ Finset.range (n.val+1),
    Nat.choose m.val i*Nat.choose n.val j*capped (min i j) (falseCount m n i j))

noncomputable def trueCell (m n : Bin) := fiberSum price m n/(2:ℝ)^(m.val+n.val)
noncomputable def capCell (m n : Bin) := (weight m n:ℝ)/((unit:ℝ)*2^30)

theorem cap_as_fiber (m n : Bin) :
    capCell m n = fiberSum (fun k c => (capped k c:ℝ)/unit) m n/(2:ℝ)^(m.val+n.val) := by
  unfold capCell weight fiberSum
  push_cast
  simp_rw [mul_div_assoc',←Finset.sum_div]
  have power : (2:ℝ)^(30-(m.val+n.val))*2^(m.val+n.val) = 2^30 := by
    rw [←pow_add,show 30-(m.val+n.val)+(m.val+n.val)=30 by omega]
  have hu : (unit:ℝ)≠0 := by norm_num [unit]
  rw [←power]
  field_simp <;> ring

theorem cell_error (m n : Bin) :
    0 ≤ capCell m n - trueCell m n ∧ capCell m n - trueCell m n ≤ 1/unit := by
  rw [cap_as_fiber,trueCell]
  have pos : 0 < (2:ℝ)^(m.val+n.val) := by positivity
  have a := fiber_mono (fun k c => (price_budget k c).1) m n
  have b := fiber_mono (fun k c => (price_budget k c).2) m n
  rw [fiber_add,fiber_const] at b
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right a pos.le)
  · rw [←sub_div,div_le_iff₀ pos]
    linarith only [b, mul_comm ((2:ℝ)^(m.val+n.val)) (1/(unit:ℝ))]

/-- Exactly the conditional probability of an equal pair and its two equiprobable orientations. -/
theorem equal_pair_law (ff ft tf tt a : ℝ)
    (mass : ff+ft+tf+tt=1) (left : ff+ft=1/2) (right : ff+tf=1/2)
    (corr : ff-ft-tf+tt=a) :
    ff+tt=(1+a)/2 ∧ ff=tt ∧ ft=tf ∧ ft+tf=(1-a)/2 := by
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms PauliSocket.cell_error
end PauliSocket
