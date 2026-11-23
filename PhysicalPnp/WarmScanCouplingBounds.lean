import PhysicalPnp.WarmScanCoupling

/-! Finite-time distance to the normalized Gibbs law from every start.
A concrete update budget converts the degree-four influence bound into binary accuracy. -/

namespace PhysicalPnp.WarmScanCoupling

open GibbsLastUpdate (Spins)
open GibbsBarrier (Kernel average mass)
open RandomScanLaws (atTime)
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev scan [Nonempty V] (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) := GibbsSingleSpin.randomScan E pos (uniform V)

def gibbs (E : Spins V → ℕ) (z : ℝ) (f : Spins V → ℝ) := mass (fun x => z^(E x)) f / ∑ x, z^(E x)

private theorem atTime_sum {X : Type*} [Fintype X] (K : Kernel X) (t : ℕ) (f g : X → ℝ) (x : X) :
    atTime K t (fun y => f y+g y) x = atTime K t f x+atTime K t g x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [atTime,funext ih,RandomScanLaws.average_add]

omit [DecidableEq V] in
private theorem osc (f : Spins V → ℝ) (bounded : ∀ y, f y∈Set.Icc (0:ℝ) 1) (xy : Pair V) :
    f xy.1 ≤ f xy.2 + distance xy := by
  by_cases e : xy.1=xy.2
  · simp [distance,e]
  · have one : (1:ℝ) ≤ distance xy := by
      change 1≤(hammingDist xy.1 xy.2:ℝ)
      exact_mod_cast (hammingDist_pos.mpr e)
    linarith only [one,(bounded xy.1).2,(bounded xy.2).1]

theorem pair_bound [Nonempty V] (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) {a : ℝ} (nonneg : 0≤a)
    (stable : Influence (GibbsHeatCoins.coins E pos) a) (t : ℕ) (f : Spins V → ℝ)
    (bounded : ∀ y, f y∈Set.Icc (0:ℝ) 1) (x y : Spins V) :
    atTime (scan E pos) t f x ≤ atTime (scan E pos) t f y + rate (Fintype.card V) a^t*hammingDist x y := by
  let C := shared (GibbsHeatCoins.coins E pos) (uniform V)
  have h := RandomScanLaws.atTime_mono C t (osc f bounded) (x,y)
  rw [atTime_sum] at h
  change atTime (shared _ _) t (fun w => f w.1) (x,y) ≤
    atTime (shared _ _) t (fun w => f w.2) (x,y) + atTime C t distance (x,y) at h
  rw [iter_left,iter_right] at h
  exact h.trans (add_le_add_left (iter_distance _ nonneg stable t (x,y)) _)

private theorem weighted_average [Nonempty V] (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) (f : Spins V → ℝ) :
    mass (fun x => z^(E x)) (average (scan E pos) f) = mass (fun x => z^(E x)) f := by
  calc
    _ = ∑ y, (∑ x, z^(E x)*(scan E pos).prob x y)*f y := by
      simp only [mass,average,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun y _ => congrArg (· * f y) (GibbsSingleSpin.randomScan_preserves E pos (uniform V) y))

theorem stationary [Nonempty V] (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) (t : ℕ) (f : Spins V → ℝ) :
    mass (fun x => z^(E x)) (atTime (scan E pos) t f) = mass (fun x => z^(E x)) f := by
  induction t with
  | zero => rfl
  | succ t ih => exact (weighted_average E pos (atTime (scan E pos) t f)).trans ih

theorem observation_error [Nonempty V] (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) {a : ℝ} (nonneg : 0≤a)
    (stable : Influence (GibbsHeatCoins.coins E pos) a) (t : ℕ) (f : Spins V → ℝ)
    (bounded : ∀ y, f y∈Set.Icc (0:ℝ) 1) (x : Spins V) :
    |atTime (scan E pos) t f x - gibbs E z f| ≤ (Fintype.card V:ℝ)*rate (Fintype.card V) a^t := by
  let F := atTime (scan E pos) t f
  let w (y : Spins V) := z^(E y)
  let Z := ∑ y, w y
  let R := (Fintype.card V:ℝ)*rate (Fintype.card V) a^t
  have zp : 0<Z := Finset.sum_pos (fun _ _ => pow_pos pos _) Finset.univ_nonempty
  have diff (u v : Spins V) : F u ≤ F v + R := by
    have power := pow_nonneg (rate_nonneg (n:=Fintype.card V) Fintype.card_pos nonneg) t
    have size : (hammingDist u v : ℝ) ≤ Fintype.card V := by exact_mod_cast (hammingDist_le_card_fintype (x:=u) (y:=v))
    have b := pair_bound E pos nonneg stable t f bounded u v
    exact b.trans (add_le_add_left ((mul_le_mul_of_nonneg_left size power).trans_eq (mul_comm _ _)) _)
  have lower : (F x-R)*Z ≤ mass w F := by
    rw [show (F x-R)*Z = ∑ y, w y*(F x-R) by simp only [Z,← Finset.sum_mul,mul_comm (F x-R)]]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by linarith only [diff x y]) (pow_nonneg pos.le _)
  have upper : mass w F ≤ (F x+R)*Z := by
    rw [show (F x+R)*Z = ∑ y, w y*(F x+R) by simp only [Z,← Finset.sum_mul,mul_comm (F x+R)]]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (diff y x) (pow_nonneg pos.le _)
  have eq : mass w F = mass w f := stationary E pos t f
  rw [eq] at lower upper
  change |F x - mass w f/Z| ≤ R
  exact abs_sub_le_iff.mpr ⟨by linarith only [(le_div_iff₀ zp).mpr lower],by linarith only [(div_le_iff₀ zp).mpr upper]⟩

/-- For every event simultaneously, this is a bound on total variation from equilibrium. -/
theorem event_error [Nonempty V] (E : Spins V → ℕ) {z : ℝ} (pos : 0<z) {a : ℝ} (nonneg : 0≤a)
    (stable : Influence (GibbsHeatCoins.coins E pos) a) (t : ℕ) (event : Spins V → Prop) [DecidablePred event] (x : Spins V) :
    |atTime (scan E pos) t (GibbsBarrier.mark event) x - GibbsPatterns.probability E z event| ≤
      (Fintype.card V:ℝ)*rate (Fintype.card V) a^t := by
  have same : gibbs E z (GibbsBarrier.mark event) = GibbsPatterns.probability E z event := by
    classical
    simp only [gibbs,mass,GibbsPatterns.probability,GibbsPatterns.mass,if_true]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : event y <;> simp [GibbsBarrier.mark,h]
  rw [← same]
  exact observation_error E pos nonneg stable t _ (fun y => by by_cases h : event y <;> simp [GibbsBarrier.mark,h]) x

/-- Halve the error once per batch, first paying for the binary size of the number of sites. -/
def budget (n k : ℕ) := (7*n)*(n.size+k)

theorem budget_polynomial (n k : ℕ) : budget n k ≤ 7*n*(n+k) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) _)

theorem batch (n : ℕ) (size : 0<n) : rate n (4/7)^(7*n) ≤ 1/2 := by
  let c : ℝ := (3/7)/(n:ℝ)
  have pn : 0<(n:ℝ) := by exact_mod_cast size
  have cp : 0≤c := by dsimp [c]; positivity
  have exactRate : rate n (4/7) = 1-c := by unfold rate c; ring
  have rn := rate_nonneg size (by norm_num : (0:ℝ)≤4/7)
  rw [exactRate] at rn ⊢
  have growth := one_add_mul_sub_le_pow (a:=1+c) (by linarith : -(1:ℝ)≤1+c) (7*n)
  have scale : ((7*n:ℕ):ℝ)*c=3 := by dsimp [c]; push_cast; field_simp
  have two : 2≤(1+c)^(7*n) := by rw [show (1+c)-1=c by ring,scale] at growth; linarith
  have ground : ((1-c)^(7*n))*((1+c)^(7*n))≤1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg rn (by linarith)) (by nlinarith only [sq_nonneg c])
  linarith only [ground,mul_le_mul_of_nonneg_left two (pow_nonneg rn (7*n))]

theorem at_budget (n k : ℕ) (size : 0<n) : (n:ℝ)*rate n (4/7)^(budget n k) ≤ (1/2:ℝ)^k := by
  have encoded : (n:ℝ) ≤ (2:ℝ)^n.size := by exact_mod_cast (Nat.size_le.mp (le_refl n.size)).le
  rw [budget,pow_mul]
  calc
    _ ≤ (2:ℝ)^n.size*(1/2)^(n.size+k) := mul_le_mul encoded
      (pow_le_pow_left₀ (pow_nonneg (rate_nonneg size (by norm_num)) _) (batch n size) _)
      (pow_nonneg (pow_nonneg (rate_nonneg size (by norm_num)) _) _) (by positivity)
    _ = _ := by rw [pow_add,← mul_assoc,← mul_pow]; norm_num

theorem bounded_event [Nonempty V] (E : Spins V → ℕ) {z : ℝ} (pos : 0<z)
    (stable : Influence (GibbsHeatCoins.coins E pos) (4/7)) (k : ℕ) (event : Spins V → Prop) [DecidablePred event] (x : Spins V) :
    |atTime (scan E pos) (budget (Fintype.card V) k) (GibbsBarrier.mark event) x - GibbsPatterns.probability E z event| ≤ (1/2:ℝ)^k :=
  (event_error E pos (by norm_num) stable _ event x).trans (at_budget _ _ Fintype.card_pos)

end

end PhysicalPnp.WarmScanCoupling
