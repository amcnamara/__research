import PhysicalPnp.DetectorPlacementDrivenJoint

/-! Combine b prepared bits with any additional equilibrated finite workspace.
The bit law may depend on the visible signs and on the equilibrated state.
Only the prepared bits enter the count. -/
namespace PhysicalPnp.DetectorPlacement.DrivenJoint

open Std.Sat Cooling Neighborhood GibbsBarrier
open DetectorPlacementDriven (window)
open scoped BigOperators
noncomputable section

abbrev Bits (b : ℕ) := Fin b→Bool

variable {A : Type*} [Fintype A]

def reference (b : ℕ) (π : A→ℝ) (u : A × Bits b) := π u.1*Workspace.uniform u.2

def initial (n b : ℕ) (π : A→ℝ) (cond : Pattern n→A→Bits b→ℝ) : Environment.Joint n (A × Bits b)→ℝ :=
  Workspace.joint n (fun S u=>π u.1*cond S u.1 u.2)

theorem reference_total (π : A→ℝ) (norm : ∑a,π a=1) (b : ℕ) :
    ∑u,reference b π u=1 := by
  rw [Fintype.sum_prod_type]; simp only [reference,←Finset.mul_sum,Workspace.uniform_total,mul_one,norm]

theorem initialized_total (π : A→ℝ) (norm : ∑a,π a=1) (cond : Pattern n→A→Bits b→ℝ)
    (prob : ∀S a,∑m,cond S a m=1) : ∑u,initial n b π cond u=1 := by
  apply Workspace.joint_total; intro S
  rw [Fintype.sum_prod_type]; simp only [←Finset.mul_sum,prob,mul_one,norm]

omit [Fintype A] in
theorem prepared_bits (π : A→ℝ) (hπ : ∀a,0≤π a) (cond : Pattern n→A→Bits b→ℝ)
    (hcond : ∀S a m,0≤cond S a m) (prob : ∀S a,∑m,cond S a m=1) :
    Environment.Prepared (reference b π) ((2:ℝ)^b) (initial n b π cond) := by
  intro u
  apply mul_le_mul_of_nonneg_left _ ((Locality.distribution n).1 u.1)
  have small : cond u.1 u.2.1 u.2.2≤1 := by
    rw [←prob u.1 u.2.1]
    exact Finset.single_le_sum (fun m _=>hcond _ _ m) (Finset.mem_univ _)
  calc
    _ ≤ π u.2.1 := mul_le_of_le_one_right (hπ _) small
    _ = _ := by
      change π _ = (2:ℝ)^b*(π _*(1/(Fintype.card (Bits b):ℝ)))
      have card : Fintype.card (Bits b)=2^b := by simp [Bits]
      rw [card,Nat.cast_pow,Nat.cast_ofNat]; field_simp

/-- A finite preset run. The reference of A can have zero-probability states.
The first hidden component begins in that reference independently of the
visible signs. The other b bits admit every conditional initialization. -/
structure Run (F : CNF (Fin n)) (A : Type*) [Fintype A] (b r : ℕ) where
  π : A→ℝ
  nonneg : ∀ a,0≤π a
  normalized : ∑a,π a=1
  cond : Pattern n→A→Bits b→ℝ
  cond_nonneg : ∀S a m,0≤cond S a m
  cond_total : ∀S a,∑m,cond S a m=1
  t : ℕ
  β : ℕ→ℝ
  K : ℕ→Kernel (Environment.Joint n (A × Bits b))
  temperatures : ∀j,j<t→0≤β j
  localMoves : ∀j,j<t→Environment.bounded (K j) r
  stable : ∀j,j<t→Environment.stable F (β j) (reference b π) (K j)

variable {F : CNF (Fin n)}

def Run.hit (R : Run F A b r) := Environment.scheduleHit F (initial n b R.π R.cond) (window R.K 0 R.t)
def Run.charge (R : Run F A b r) := Driven.width F * Driven.variation R.β (R.t-1)

theorem Run.bound (R : Run F A b r) (z : Pattern n) (one : ground F={z}) :
    R.hit ≤ ((2:ℝ)^b*R.t*((punctured z r).card:ℝ)/(2:ℝ)^n)*Real.exp R.charge := by
  apply total_bound F z one R.β (reference b R.π)
    (fun u=>mul_nonneg (R.nonneg u.1) (by unfold Workspace.uniform; positivity))
    (reference_total R.π R.normalized b) _ (by positivity) _ _
    (prepared_bits R.π R.nonneg R.cond R.cond_nonneg R.cond_total) R.K R.t r
    R.temperatures R.localMoves R.stable
  intro u
  exact mul_nonneg ((Locality.distribution n).1 _)
    (mul_nonneg (R.nonneg _) (R.cond_nonneg ..))

/-- The memory contribution and the drive are additive in natural-log units.
Success itself ensures positive update count and positive boundary volume. -/
theorem Run.necessary (R : Run F A b r) (z : Pattern n) (one : ground F={z})
    (p : ℝ) (hp : 0<p) (worked : p≤R.hit) :
    n*Real.log 2 + Real.log p - Real.log (R.t*(punctured z r).card:ℕ) ≤
      b*Real.log 2 + R.charge := by
  let v := R.t*(punctured z r).card
  have scaled : p*(2:ℝ)^n ≤ (2:ℝ)^b*(v:ℝ)*Real.exp R.charge := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2^n)).mp
    apply (worked.trans (R.bound z one)).trans_eq
    simp only [v,Nat.cast_mul]; ring
  have pos : 0<p*(2:ℝ)^n := mul_pos hp (by positivity)
  have posV : 0<(v:ℝ) := by
    have h:=pos_of_mul_pos_left (pos.trans_le scaled) (Real.exp_pos _).le
    exact pos_of_mul_pos_right h (by positivity)
  have L:=Real.log_le_log pos scaled
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow,Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) posV.ne',Real.log_pow,Real.log_exp] at L
  change n*Real.log 2+Real.log p-Real.log (v:ℝ)≤b*Real.log 2+R.charge
  linarith only [L]

end
end PhysicalPnp.DetectorPlacement.DrivenJoint
