import PhysicalPnp.ReferenceReadout
import PhysicalPnp.ThermalShotNoise

/-! A test of the single-reference-spin Gibbs readout on a nearest-neighbor
chain. A hidden mismatch bond at the far end changes one on-sector ground
state into none. The reference spin has exactly one incident bond for n≥1. -/

namespace PhysicalPnp.ReferenceChain

open HotChain (Spins mismatch)
open ReferenceReadout (occupancy odds decode)
open HotReadout (fugacity)
open Precision QuantumReadout ThermalShotNoise

/-- Left spin is the observed reference. There are n internal spins. The
final interaction is either the ordinary bond to fixed false or a zero term. -/
def energy : (n : ℕ) → Bool → Bool → Spins n → ℕ
  | 0, pinned, left, _ => if pinned then mismatch left false else 0
  | n+1, pinned, left, x => mismatch left (x 0) + energy n pinned (x 0) (Fin.tail x)

theorem reference_bond (n : ℕ) (pinned : Bool) (x : Spins (n+1)) :
    ∃ rest : ℕ, ∀ left, energy (n+1) pinned left x = mismatch left (x 0)+rest :=
  ⟨_,fun _ => rfl⟩

theorem common_size (n : ℕ) : Fintype.card (Bool × Spins n) = 2^(n+1) := by
  simp [Spins,Fintype.card_fun,pow_succ,Nat.mul_comm]

theorem energy_cap (n : ℕ) (pinned left : Bool) (x : Spins n) : energy n pinned left x ≤ n+1 := by
  induction n generalizing left with
  | zero => cases pinned <;> cases left <;> decide +revert
  | succ n ih =>
    have h := ih (x 0) (Fin.tail x)
    have loc : mismatch left (x 0) ≤ 1 := by unfold mismatch; split <;> decide
    rw [energy]
    omega

theorem pinned_as_chain (n : ℕ) (left : Bool) : energy n true left = HotChain.energy n left false := by
  induction n generalizing left with
  | zero => rfl
  | succ n ih => funext x; simp only [energy,HotChain.energy,ih]

private theorem free_zero (n : ℕ) (l : Bool) (x : Spins n) :
    energy n false l x=0 ↔ ∀ i, x i=l := by
  induction n generalizing l with
  | zero => simp [energy]
  | succ n ih =>
    simp only [energy,Nat.add_eq_zero_iff,ih,Fin.forall_fin_succ,Fin.tail]
    have edge : mismatch l (x 0)=0 ↔ x 0=l := by by_cases h : l=x 0 <;> simp [mismatch,h,eq_comm]
    rw [edge]
    by_cases e : x 0=l <;> simp [e]

theorem zero_iff (n : ℕ) (pinned left : Bool) (x : Spins n) :
    energy n pinned left x=0 ↔ (pinned=true → left=false) ∧ x=(fun _ => left) := by
  cases pinned with
  | false => simp [free_zero,funext_iff]
  | true =>
    rw [pinned_as_chain,HotChain.energy_zero]
    cases left <;> simp [funext_iff]

theorem ground_count (n : ℕ) (pinned left : Bool) :
    Fintype.card {x : Spins n // energy n pinned left x=0} = if pinned && left then 0 else 1 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (zero_iff n pinned left))]
  cases pinned <;> cases left <;> simp

def population (n : ℕ) (pinned : Bool) (z : ℚ) :=
  occupancy (energy n pinned false) (energy n pinned true) z

/-- The actual one-spin odds decoder reads opposite answers for the two
boundary conditions once modulus q−1 distinguishes zero from one. -/
theorem decoded (n q : ℕ) (hq : 3≤q) (pinned : Bool) :
    decode (q-1) (odds (population n pinned (fugacity q))) = if pinned then 0 else 1 := by
  have reference : Fintype.card {x : Spins n // energy n pinned false x=0} = 1 := by
    rw [ground_count]; simp
  rw [population,ReferenceReadout.read_sectors _ _ (by omega : 1<q)
    (energy_cap n pinned false) (energy_cap n pinned true) reference,ground_count]
  cases pinned <;> simp [Nat.mod_eq_of_lt (show 1<q-1 by omega)]

theorem free_partition (n : ℕ) (l : Bool) (z : ℚ) :
    Gibbs.partition (energy n false l) z = (1+z)^n := by
  induction n generalizing l with
  | zero => simp [Gibbs.partition,energy]
  | succ n ih =>
    rw [Gibbs.partition,← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
      (fun x => z^energy (n+1) false l x),Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Fin.consEquiv_apply,energy,Fin.cons_zero,Fin.tail_cons,pow_add,←Finset.mul_sum]
    change z^mismatch l true * Gibbs.partition (energy n false true) z +
      z^mismatch l false * Gibbs.partition (energy n false false) z = _
    rw [ih,ih,pow_succ]
    cases l <;> simp [mismatch] <;> ring

theorem free_population (n : ℕ) {z : ℚ} (hz : 0≤z) : population n false z = 1/2 := by
  rw [population,occupancy,free_partition,free_partition]
  have pos : 0<(1+z)^n := by positivity
  field_simp
  ring

theorem pinned_population (n : ℕ) {z : ℚ} (hz : 0≤z) :
    population n true z = 1/2-1/2*((1-z)/(1+z))^(n+1) := by
  have sum := HotChain.total n z
  have diff := HotChain.gap n z
  change Gibbs.partition _ _ + Gibbs.partition _ _ = _ at sum
  change Gibbs.partition _ _ - Gibbs.partition _ _ = _ at diff
  rw [population,occupancy,pinned_as_chain,pinned_as_chain,sum,div_pow]
  have pos : 0<(1+z)^(n+1) := by positivity
  apply (div_eq_iff pos.ne').mpr
  calc
    _ = ((1+z)^(n+1)-(1-z)^(n+1))/2 := by linarith only [sum,diff]
    _ = _ := by field_simp [pos.ne']; ring

def scale (n q : ℕ) := (2*q-1)^(n+1)

private theorem scale_pos (n q : ℕ) (hq : 0<q) : 0<scale n q := by
  exact pow_pos (by omega : 0<2*q-1) _

theorem hot_populations (n q : ℕ) (hq : 0<q) :
    population n false (fugacity q)=1/2 ∧
    population n true (fugacity q)=1/2-1/(2*(scale n q:ℚ)) := by
  have hz := (HotReadout.fugacity_mem hq).1
  refine ⟨free_population n hz, ?_⟩
  have h : (0:ℚ)<q := by exact_mod_cast hq
  have b : (0:ℚ)<((2*q-1:ℕ):ℚ) := by exact_mod_cast (show (0:ℕ)<2*q-1 by omega)
  have eq : (1-fugacity q)/(1+fugacity q) = 1/((2*q-1:ℕ):ℚ) := by
    apply (div_eq_div_iff (by linarith : (1+fugacity q)≠0) b.ne').mpr
    rw [HotReadout.fugacity_eq hq,Nat.cast_sub (by omega : 1≤2*q)]
    push_cast
    field_simp
    ring
  rw [pinned_population n hz,eq,div_pow,one_pow,scale,Nat.cast_pow]
  ring

noncomputable def rate (n q : ℕ) (pinned : Bool) : ℝ := (population n pinned (fugacity q) : ℚ)

theorem rates (n q : ℕ) (hq : 0<q) :
    rate n q false=1/2 ∧ rate n q true=1/2-1/(2*(scale n q:ℝ)) := by
  obtain ⟨a,b⟩ := hot_populations n q hq
  constructor <;> unfold rate
  · rw [a]; norm_num
  · rw [b]; push_cast; rfl

theorem population_gap (n q : ℕ) (hq : 0<q) :
    rate n q false-rate n q true = 1/(2*(scale n q:ℝ)) := by
  rw [(rates n q hq).1,(rates n q hq).2,sub_sub_cancel]

theorem population_band {n q : ℕ} (hn : 1≤n) (hq : 2≤q) :
    rate n q true ∈ Set.Icc (4/9:ℝ) (1/2) := by
  have big : 9≤scale n q := calc
    9 = 3^2 := by decide
    _ ≤ 3^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (by omega : 3≤2*q-1) _
  have b : (9:ℝ)≤scale n q := by exact_mod_cast big
  have a := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<18) (show 18≤2*(scale n q:ℝ) by linarith)
  rw [(rates n q (by omega)).2]
  exact ⟨by linarith only [a], sub_le_self _ (by positivity)⟩

private theorem rate_mem (n q : ℕ) (hq : 0<q) (pinned : Bool) :
    rate n q pinned ∈ Set.Icc (0:ℝ) 1 := by
  have k : 1≤(scale n q:ℝ) := by exact_mod_cast scale_pos n q hq
  cases pinned with
  | false => rw [(rates n q hq).1]; norm_num
  | true =>
    rw [(rates n q hq).2]
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (show 2≤2*(scale n q:ℝ) by linarith)
    exact ⟨by linarith only [inv], by linarith only [show (0:ℝ)≤1/(2*scale n q) by positivity]⟩

/-- The variance factor divided by the squared population separation. -/
theorem sample_scale (n q : ℕ) (hq : 0<q) :
    rate n q false*(1-rate n q true) =
      ((scale n q*(scale n q+1):ℕ):ℝ) * (rate n q false-rate n q true)^2 := by
  rw [population_gap n q hq,(rates n q hq).1,(rates n q hq).2]
  have ne : (scale n q:ℝ) ≠ 0 := by exact_mod_cast (scale_pos n q hq).ne'
  push_cast
  field_simp
  ring

private theorem ordered (n q : ℕ) (hq : 0<q) : rate n q true < rate n q false := by
  have k : (0:ℝ)<scale n q := by exact_mod_cast scale_pos n q hq
  apply sub_pos.mp
  rw [population_gap n q hq]
  positivity

private theorem budget_of (n q t : ℕ) (hq : 0<q)
    (h : cross (rate n q false) (rate n q true)^2 ≤ 9*t*(rate n q false-rate n q true)^2) :
    scale n q*(scale n q+1) ≤ 9*t := by
  have b := (variance_le_cross (rate_mem n q hq false) (rate_mem n q hq true)).trans h
  rw [sample_scale n q hq] at b
  exact_mod_cast (mul_le_mul_right (sq_pos_of_pos (sub_pos.mpr (ordered n q hq)))).mp b

/-- Every bounded-error test of the reference-spin samples must use at least
K(K+1)/9 draws, where K=(2q−1)^(n+1). -/
theorem shot_budget (n q : ℕ) (hq : 0<q) {t : ℕ} (test : ShotTest t)
    (yes : 2/3 ≤ test.accept (rate n q false)) (no : test.accept (rate n q true) ≤ 1/3) :
    scale n q*(scale n q+1) ≤ 9*t :=
  budget_of n q t hq (classical_bound (rate_mem n q hq false) (rate_mem n q hq true) test yes no)

theorem threshold_budget (n q t : ℕ) (hq : 0<q) (enough : 12*(scale n q*(scale n q+1)) ≤ t) :
    let test := countTest (cutoff (t*(rate n q false+rate n q true)/2)) t 0
    2/3 ≤ test.accept (rate n q false) ∧ test.accept (rate n q true) ≤ 1/3 := by
  apply threshold_suffices (rate_mem n q hq false) (rate_mem n q hq true) (ordered n q hq)
  rw [mul_assoc,sample_scale n q hq,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast enough

theorem coherent_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n q : ℕ) (hq : 0<q) {t : ℕ} (U : Register t →ₗᵢ[ℂ] E) (S : Submodule ℂ E)
    [S.HasOrthogonalProjection]
    (yes : 2/3 ≤ yesProbability S (U (copies (rate n q false) t)))
    (no : yesProbability S (U (copies (rate n q true) t)) ≤ 1/3) :
    scale n q*(scale n q+1) ≤ 9*t :=
  budget_of n q t hq (collective_bound (rate_mem n q hq false) (rate_mem n q hq true) U S yes no)

/-- Cut an open path at the observed spin. k free spins lie on its left,
listed from the probe towards the free end, and d spins lie on its right,
listed from the probe towards the hidden boundary. -/
def probeEnergy (k d : ℕ) (pinned b : Bool) (x : Spins k × Spins d) :=
  energy k false b x.1 + energy d pinned b x.2

theorem probe_partition (k d : ℕ) (pinned b : Bool) (z : ℚ) :
    Gibbs.partition (probeEnergy k d pinned b) z =
      (1+z)^k * Gibbs.partition (energy d pinned b) z := by
  calc
    _ = Gibbs.partition (energy k false b) z * Gibbs.partition (energy d pinned b) z := by
      unfold Gibbs.partition
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      simp only [probeEnergy,pow_add,Finset.mul_sum]
    _ = _ := by rw [free_partition]

/-- Only the distance to the hidden bond appears in this one-site marginal.
All of the spins between the probe and the free end cancel from the ratio. -/
theorem interior_probe (k d : ℕ) (pinned : Bool) {z : ℚ} (hz : 0≤z) :
    occupancy (probeEnergy k d pinned false) (probeEnergy k d pinned true) z = population d pinned z := by
  rw [population,occupancy,occupancy,probe_partition,probe_partition,←mul_add]
  exact mul_div_mul_left _ _ (by positivity : (1+z)^k ≠ 0)

theorem near_boundary_gap (k q : ℕ) (hq : 0<q) :
    occupancy (probeEnergy k 0 false false) (probeEnergy k 0 false true) (fugacity q) -
    occupancy (probeEnergy k 0 true false) (probeEnergy k 0 true true) (fugacity q) =
      1/(2*((2*q-1:ℕ):ℚ)) := by
  have h := hot_populations 0 q hq
  rw [interior_probe k 0 false (HotReadout.fugacity_mem hq).1,interior_probe k 0 true (HotReadout.fugacity_mem hq).1,
    h.1,h.2,sub_sub_cancel]
  simp [scale]

end PhysicalPnp.ReferenceChain
