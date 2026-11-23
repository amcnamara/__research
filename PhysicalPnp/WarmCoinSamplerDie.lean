import PhysicalPnp.WarmCoinSamplerTickets
import PhysicalPnp.WarmScanCoupling

/-! At fugacity three quarters, signed unit costs with at most four incident
bonds require just one fixed range of integer tickets for the local coin.
Combining that die with the site address gives the exact random-scan kernel. -/
namespace PhysicalPnp.WarmCoinSampler

open GibbsLastUpdate (Spins)
open GibbsBarrier (average)
open RandomScanLaws (atTime)
variable {I : Type*} [DecidableEq I]

/-- The least common multiple of 2, 7, 25, 91, 337. -/
def die : ℕ := 1533350

/-- a and b are the incident-bond costs for writing false and true. -/
def quota (a b : ℕ) : ℕ :=
  let d := max (a-b) (b-a)
  (die / (3^d+4^d)) * (if a≤b then 3^d else 4^d)

theorem table (a b : ℕ) (ha : a≤4) (hb : b≤4) :
    quota a b≤die ∧ (quota a b:ℝ)/die=(3/4:ℝ)^b/((3/4:ℝ)^a+(3/4:ℝ)^b) := by
  interval_cases a <;> interval_cases b <;> norm_num [quota,die]

private theorem threshold_mean (n : ℕ) (hn : n≤die) (a b : ℝ) :
    mean (fun j : Fin die=> if j.val<n then a else b)=(n:ℝ)/die*a+(1-(n:ℝ)/die)*b := by
  have count : (Finset.univ.filter (fun j : Fin die=>j.val<n)).card=n := by
    rw [←Fintype.card_subtype]
    exact Fintype.card_fin_lt_of_le hn
  have part (j : Fin die) : (if j.val<n then a else b)=(if j.val<n then a-b else 0)+b := by split <;> simp
  simp only [mean,part,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    Finset.sum_const,nsmul_eq_mul,count,Finset.card_univ,Fintype.card_fin]
  have nonzero : (die:ℝ)≠0 := by norm_num [die]
  field_simp [nonzero]
  ring

private theorem mean_product {A B : Type*} [Fintype A] [Fintype B] (f : A×B→ℝ) :
    mean f=mean (fun i:A=>mean (fun j:B=>f (i,j))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div,mul_comm]

/-- Uniform joint ticket, decoded into one site and one local coin. -/
def move {P : ℕ} (address : Fin P ≃ I) (limit : I→Spins I→ℕ) (x : Spins I) (t : Fin (P*die)) : Spins I :=
  let pair : Fin P × Fin die := finProdFinEquiv.symm t
  let i := address pair.1
  Function.update x i (decide (pair.2.val<limit i x))

private theorem die_site [Fintype I] (E : Spins I→ℕ) (limit : I→Spins I→ℕ)
    (bound : ∀i x,limit i x≤die) (correct : ∀i x,(limit i x:ℝ)/die=(GibbsHeatCoins.coins E (z:=3/4) (by norm_num)).prob i x true)
    (f : Spins I→ℝ) (x : Spins I) (i : I) :
    mean (fun j:Fin die=>f (Function.update x i (decide (j.val<limit i x)))) =
      average (GibbsSingleSpin.site E (z:=3/4) (by norm_num) i) f x := by
  let C := GibbsHeatCoins.coins E (z:=3/4) (by norm_num)
  have base := C.normalized i x
  rw [Fintype.sum_bool] at base
  have other : C.prob i x false=1-C.prob i x true := by linarith
  have pt (j : Fin die) : f (Function.update x i (decide (j.val<limit i x)))=
      if j.val<limit i x then f (Function.update x i true) else f (Function.update x i false) := by
    by_cases h : j.val<limit i x <;> simp only [h,decide_true,decide_false,if_true,if_false]
  rw [←GibbsHeatCoins.one_eq]
  simp only [pt,threshold_mean _ (bound i x),correct,GibbsLastUpdate.one,Fintype.sum_bool]
  change _=C.prob i x true*_+C.prob i x false*_
  rw [other]

theorem move_mean [Fintype I] [Nonempty I] {P : ℕ} (address : Fin P ≃ I) (E : Spins I→ℕ)
    (limit : I→Spins I→ℕ) (bound : ∀i x,limit i x≤die)
    (correct : ∀i x,(limit i x:ℝ)/die=(GibbsHeatCoins.coins E (z:=3/4) (by norm_num)).prob i x true)
    (f : Spins I→ℝ) (x : Spins I) :
    mean (fun j=>f (move address limit x j))=
      average (GibbsSingleSpin.randomScan E (z:=3/4) (by norm_num) (WarmScanCoupling.uniform I)) f x := by
  let obs (t : Fin (P*die)) := f (move address limit x t)
  have joint := mean_equiv (finProdFinEquiv : Fin P × Fin die ≃ _) obs
  change mean obs=_
  rw [←joint,mean_product]
  have per (j : Fin P) : mean (fun u : Fin die=>obs (finProdFinEquiv (j,u)))=
      average (GibbsSingleSpin.site E (z:=3/4) (by norm_num) (address j)) f x := by
    simpa only [obs,move,Equiv.symm_apply_apply] using die_site E limit bound correct f x (address j)
  simp only [per]
  rw [mean_equiv address (fun i=>average (GibbsSingleSpin.site E (z:=3/4) (by norm_num) i) f x),
    GibbsSingleSpin.randomScan,←RandomScanLaws.mixture_average]
  simp only [mean,WarmScanCoupling.uniform,←Finset.mul_sum]
  ring

theorem exact_scan [Fintype I] [Nonempty I] {P : ℕ} (address : Fin P ≃ I) (E : Spins I→ℕ)
    (limit : I→Spins I→ℕ) (bound : ∀i x,limit i x≤die)
    (correct : ∀i x,(limit i x:ℝ)/die=(GibbsHeatCoins.coins E (z:=3/4) (by norm_num)).prob i x true)
    (t : ℕ) (f : Spins I→ℝ) (x : Spins I) :
    ideal (move address limit) t f x=
      atTime (GibbsSingleSpin.randomScan E (z:=3/4) (by norm_num) (WarmScanCoupling.uniform I)) t f x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simpa only [ideal,ih,atTime] using (move_mean address E limit bound correct
      (atTime (GibbsSingleSpin.randomScan E (z:=3/4) (by norm_num) (WarmScanCoupling.uniform I)) t f) x)

theorem joint_bits (P : ℕ) : FixedBathTickets.bits (P*die)≤FixedBathTickets.bits P+21 := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
  rw [pow_add]
  exact Nat.mul_le_mul (FixedBathTickets.fits P) (by decide : die≤2^21)

def slots (P T k : ℕ) := T*(retries T k * FixedBathTickets.bits (P*die))

theorem slots_le (P T k : ℕ) :
    slots P T k ≤ T*((FixedBathTickets.bits (T+1)+k)*(FixedBathTickets.bits P+21)) :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (joint_bits P))

end PhysicalPnp.WarmCoinSampler
