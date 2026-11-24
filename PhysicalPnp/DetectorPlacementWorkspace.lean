import PhysicalPnp.DetectorPlacementEnvironment

/-! A thermal hidden register, regardless of size, contributes no factor
to the visible boundary count. A clean register starting far from its
reference law can contribute a factor as large as its number of states.
An explicitly assumed log-dimension area bound prices this resource. -/
namespace PhysicalPnp.DetectorPlacement.Workspace

open Std.Sat Cooling GibbsBarrier Neighborhood
open scoped BigOperators

variable {A : Type*} [Fintype A] [Nonempty A]

noncomputable def uniform (_ : A) : ℝ := 1/(Fintype.card A : ℝ)

noncomputable def joint (n : ℕ) (cond : Pattern n→A→ℝ) (u : Environment.Joint n A) :=
  Locality.start n u.1 * cond u.1 u.2

theorem uniform_total : (∑ a : A,uniform a)=1 := by
  have pos : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform,pos]

omit [Nonempty A] in
theorem joint_total (n : ℕ) (cond : Pattern n→A→ℝ) (total : ∀S,∑a,cond S a=1) :
    (∑ u : Environment.Joint n A,joint n cond u)=1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint,←Finset.mul_sum,total,mul_one]
  exact (Locality.distribution n).2

omit [Nonempty A] in
theorem conditional_le_one (cond : Pattern n→A→ℝ) (hcond : ∀ S a,0≤cond S a)
    (total : ∀ S,∑ a,cond S a=1) (S) (a) : cond S a≤1 := by
  rw [←total S]
  exact Finset.single_le_sum (fun i _=>hcond S i) (Finset.mem_univ a)

theorem dimension_prepared (n : ℕ) (cond : Pattern n→A→ℝ) (hcond : ∀S a,0≤cond S a)
    (total : ∀S,∑a,cond S a=1) :
    Environment.Prepared uniform (Fintype.card A) (joint n cond) := by
  have pos : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  intro u
  have le := mul_le_mul_of_nonneg_left (conditional_le_one cond hcond total u.1 u.2) ((Locality.distribution n).1 u.1)
  simpa [uniform,joint,pos] using le

omit [Fintype A] [Nonempty A] in
theorem reference_prepared (n : ℕ) (π : A→ℝ) :
    Environment.Prepared π 1 (joint n (fun _=>π)) := by intro u; simp [joint]

/-- A completely prepared value over a uniform reference attains the full
hidden dimension as its least possible likelihood ratio. -/
theorem clean_factor [DecidableEq A] (n : ℕ) (a₀ : A) (D : ℝ) :
    Environment.Prepared uniform D (joint n (fun _ a=>if a=a₀ then 1 else 0)) ↔ Fintype.card A≤D := by
  have cardPos : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  constructor
  · intro dom
    let S := spare (fun _ : Fin n=>false)
    have mem : S ∈ shelf n := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have startPos : 0<Locality.start n S := by simp [Locality.start,mem]
    have base : Locality.start n S≤Locality.start n S*(D/(Fintype.card A:ℝ)) := by
      simpa [joint,uniform,div_eq_mul_inv] using dom (S,a₀)
    have ratio : 1≤D/(Fintype.card A:ℝ) :=
      le_of_mul_le_mul_left (by simpa only [mul_one] using base) startPos
    simpa using (le_div_iff₀ cardPos).mp ratio
  · intro enough u
    have full := dimension_prepared n (fun _ a=>if a=a₀ then 1 else 0)
      (fun _ a=>by by_cases h : a=a₀ <;> simp [h]) (fun _=>by simp)
    apply (full u).trans
    apply mul_le_mul_of_nonneg_left _ ((Locality.distribution n).1 _)
    exact mul_le_mul_of_nonneg_right enough (by unfold uniform; positivity)

theorem exact_dimension (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (beta : ℝ) (nonneg : 0≤beta) (cond : Pattern n→A→ℝ) (hcond : ∀S a,0≤cond S a)
    (total : ∀S,∑a,cond S a=1) (ks : List (Kernel (Environment.Joint n A))) (r : ℕ)
    (loc : ∀K∈ks,Environment.bounded K r) (inv : ∀K∈ks,Environment.stable F beta uniform K) :
    Environment.scheduleHit F (joint n cond) ks ≤ (Fintype.card A:ℝ)*(ks.length:ℝ)*((punctured z r).card:ℝ)/(2:ℝ)^n := by
  apply Environment.schedule_at F z one beta nonneg uniform (fun _=>by unfold uniform; positivity)
    uniform_total (Fintype.card A) (by positivity) _ _ (dimension_prepared n cond hcond total) ks r loc inv
  intro u
  exact mul_nonneg ((Locality.distribution n).1 u.1) (hcond ..)

theorem dimension_bound (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (beta : ℝ) (nonneg : 0≤beta) (cond : Pattern n→A→ℝ) (hcond : ∀S a,0≤cond S a)
    (total : ∀S,∑a,cond S a=1) (ks : List (Kernel (Environment.Joint n A))) (r : ℕ)
    (loc : ∀K∈ks,Environment.bounded K r) (inv : ∀K∈ks,Environment.stable F beta uniform K) :
    Environment.scheduleHit F (joint n cond) ks ≤ (Fintype.card A:ℝ)*(ks.length:ℝ)*((2*n+3:ℕ):ℝ)^r/(2:ℝ)^n := by
  obtain ⟨z,one⟩ := Finset.card_eq_one.mp ((ground_size F).trans unique)
  apply (exact_dimension F z one beta nonneg cond hcond total ks r loc inv).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have limit : (punctured z r).card≤(2*n+3)^r := by
    simpa [Site,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm,Nat.add_assoc] using (Nat.le_succ _).trans (punctured_bound z r)
  exact_mod_cast limit

omit [Nonempty A] in
/-- A fresh hidden register already in its reference distribution can be
arbitrarily large. Its internal motion is unrestricted by the visible radius. -/
theorem reference_bound (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (beta : ℝ) (nonneg : 0≤beta) (π : A→ℝ) (pos : ∀a,0≤π a) (norm : ∑a,π a=1)
    (ks : List (Kernel (Environment.Joint n A))) (r : ℕ)
    (loc : ∀K∈ks,Environment.bounded K r) (inv : ∀K∈ks,Environment.stable F beta π K) :
    Environment.scheduleHit F (joint n (fun _=>π)) ks ≤
      (ks.length:ℝ)*((punctured z r).card:ℝ)/(2:ℝ)^n := by
  simpa only [one_mul] using Environment.schedule_at F z one beta nonneg π pos norm 1 zero_le_one
    (joint n (fun _=>π)) (fun u=>mul_nonneg ((Locality.distribution n).1 _) (pos u.2)) (reference_prepared n π)
    ks r loc inv

/-- If the initial hidden reference is uniform, an independent entropy-area
cap on distinguishable controller states imposes an area floor at a specified
success probability. Inputs and visible sensors are separate resources. -/
theorem area_needed (F : CNF (Fin n)) (z : Pattern n) (one : ground F={z})
    (beta : ℝ) (nonneg : 0≤beta) (cond : Pattern n→A→ℝ) (hcond : ∀S a,0≤cond S a)
    (total : ∀S,∑a,cond S a=1) (ks : List (Kernel (Environment.Joint n A))) (r : ℕ)
    (loc : ∀K∈ks,Environment.bounded K r) (inv : ∀K∈ks,Environment.stable F beta uniform K)
    (p area planckArea : ℝ) (positive : 0<p) (worked : p≤Environment.scheduleHit F (joint n cond) ks)
    (scale : 0<planckArea) (cap : Real.log (Fintype.card A) ≤ area/(4*planckArea)) :
    4*planckArea*(n*Real.log 2 + Real.log p - Real.log (ks.length*(punctured z r).card : ℕ)) ≤ area := by
  let h := ks.length*(punctured z r).card
  have b := (le_div_iff₀ (by positivity : (0:ℝ)<2^n)).mp
    (worked.trans (exact_dimension F z one beta nonneg cond hcond total ks r loc inv))
  have product : p*(2:ℝ)^n ≤ Fintype.card A * (h:ℝ) := by simpa [h,Nat.cast_mul,mul_assoc] using b
  have hp : 0<p*(2:ℝ)^n := mul_pos positive (by positivity)
  have aPos : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hPos : (0:ℝ)<h := pos_of_mul_pos_right (hp.trans_le product) aPos.le
  have logs := Real.log_le_log hp product
  rw [Real.log_mul positive.ne' (by positivity),Real.log_pow,Real.log_mul aPos.ne' hPos.ne'] at logs
  have capacity := (le_div_iff₀ (by positivity : 0<4*planckArea)).mp cap
  change 4*planckArea*(n*Real.log 2 + Real.log p - Real.log (h:ℝ))≤area
  have needed : n*Real.log 2+Real.log p-Real.log (h:ℝ) ≤ Real.log (Fintype.card A) := by linarith
  exact (mul_le_mul_of_nonneg_left needed (by positivity)).trans (by simpa [mul_comm] using capacity)

private theorem bits65 (b t : ℕ) (time : t≤1000000)
    (bound : (1/2:ℝ)*2^100 ≤ 2^b*(t:ℝ)*20503) : 65≤b := by
  by_cases low : b≤64
  · exfalso
    have smaller : (2:ℝ)^b ≤ 2^64 := pow_le_pow_right₀ (by norm_num) low
    have runtime : (t:ℝ)≤1000000 := by exact_mod_cast time
    have both := mul_le_mul smaller runtime (Nat.cast_nonneg _) (by positivity)
    exact (by norm_num : ¬(1/2:ℝ)*2^100 ≤ 2^64*1000000*20503)
      (bound.trans (mul_le_mul_of_nonneg_right both (by norm_num)))
  · omega

theorem calibrated_capacity (b : ℕ) : 2^99 ≤ 2^b*1000000*20503 ↔ 65≤b := by
  constructor
  · intro feasible
    exact bits65 b 1000000 le_rfl (by
      rw [show (1/2:ℝ)*2^100=(2:ℝ)^99 by norm_num]
      exact_mod_cast feasible)
  · intro enough
    have at65 : 2^99≤2^65*1000000*20503 := by norm_num
    exact at65.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) enough)))

/-- A numeric information budget for a unique 100-variable source. A million
two-site updates with success at least one half need at least 65 hidden
binary cells when their equilibrium reference is uniform. -/
theorem hundred_bits (F : CNF (Fin 100)) (z : Pattern 100) (one : ground F={z})
    (beta : ℝ) (nonneg : 0≤beta) (b : ℕ) (cond : Pattern 100→(Fin b→Bool)→ℝ)
    (hcond : ∀S a,0≤cond S a) (total : ∀S,∑a,cond S a=1)
    (ks : List (Kernel (Environment.Joint 100 (Fin b→Bool)))) (time : ks.length≤1000000)
    (loc : ∀K∈ks,Environment.bounded K 2) (inv : ∀K∈ks,Environment.stable F beta uniform K)
    (half : 1/2 ≤ Environment.scheduleHit F (joint 100 cond) ks) : 65≤b := by
  have count : (punctured z 2).card=20503 := by
    rw [punctured_card]
    have sites : Fintype.card (Site 100)=202 := by simp [Site]
    rw [sites]
    norm_num [Finset.sum_range_succ,Nat.choose_two_right]
  have d : Fintype.card (Fin b→Bool)=2^b := by simp
  have limit := (le_div_iff₀ (by positivity : (0:ℝ)<2^100)).mp
    (half.trans (exact_dimension F z one beta nonneg cond hcond total ks 2 loc inv))
  rw [d,count,Nat.cast_pow,Nat.cast_ofNat] at limit
  exact bits65 b ks.length time limit

end PhysicalPnp.DetectorPlacement.Workspace
