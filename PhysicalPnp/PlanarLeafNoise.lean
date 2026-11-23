import PhysicalPnp.FixedBathVerifier
import PhysicalPnp.ThermalShotNoise

/-! Blind readout of an equilibrium leaf spin whose only incident check is an equality bond.
The comparisons use a common test of independently prepared one-bit outcomes.
The network, verifier input and other spins are unavailable to this test. -/
namespace PhysicalPnp.PlanarLeafNoise

open PlanarSpinGrid

/-- Total background masses with the neighbor false and true, after removing the leaf. -/
def mixture (a b z : ℚ) : ℚ := (z*a+b)/((1+z)*(a+b))

/-- The leaf attenuates the neighbor's bias by exactly the same factor for all backgrounds. -/
theorem centered {a b z : ℚ} (hs : 0 < a+b) (hz : 0 ≤ z) :
    mixture a b z - 1/2 = (1-z)/(1+z) * (b/(a+b)-1/2) := by
  have hp : 0 < 1+z := by linarith
  unfold mixture
  field_simp
  ring

theorem mixture_bound {a b z : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |mixture a b z - 1/2| ≤ (1-z)/(2*(1+z)) := by
  have pos : 0 < 1+z := by linarith
  have frac := div_nonneg hb hs.le
  have one : b/(a+b) ≤ 1 := (div_le_one hs).2 (by linarith)
  have half : |b/(a+b)-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have coeff := div_nonneg (sub_nonneg.mpr hz') pos.le
  rw [centered hs hz, abs_mul, abs_of_nonneg coeff]
  calc _ ≤ (1-z)/(1+z) * (1/2) := mul_le_mul_of_nonneg_left half coeff
       _ = _ := by field_simp; exact Or.inl (mul_comm _ _)

/-- Clamping the neighbor to either value attains the two extreme populations. -/
theorem pinned_controls (z : ℚ) :
    mixture 1 0 z = z/(1+z) ∧ mixture 0 1 z = 1/(1+z) := by simp [mixture]

def leafEnergy (E : A → ℕ) (neighbor : A → Bool) (b : Bool) (x : A) :=
  E x + HotChain.mismatch b (neighbor x)

def mass [Fintype A] (E : A → ℕ) (neighbor : A → Bool) (b : Bool) (z : ℚ) : ℚ :=
  ∑ x, if neighbor x = b then z^(E x) else 0

theorem mass_total [Fintype A] (E : A → ℕ) (h : A → Bool) (z : ℚ) :
    mass E h false z + mass E h true z = Gibbs.partition E z := by
  simp only [mass, Gibbs.partition, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h x <;> simp

theorem leaf_mixture [Fintype A] (E : A → ℕ) (h : A → Bool) (z : ℚ) :
    ReferenceReadout.occupancy (leafEnergy E h false) (leafEnergy E h true) z =
      mixture (mass E h false z) (mass E h true z) z := by
  have w (b : Bool) : Gibbs.partition (leafEnergy E h b) z =
      mass E h b z + z*mass E h (!b) z := by
    simp only [Gibbs.partition, leafEnergy, mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases b <;> cases e : h x <;> simp [HotChain.mismatch, e, pow_add, mul_comm]
  rw [ReferenceReadout.occupancy, w, w]
  simp only [Bool.not_false, Bool.not_true, mixture]
  congr 1 <;> ring

theorem leaf_bound [Fintype A] [Nonempty A] (E : A → ℕ) (h : A → Bool)
    {z : ℚ} (hz : 0 < z) (hz' : z ≤ 1) :
    |ReferenceReadout.occupancy (leafEnergy E h false) (leafEnergy E h true) z - 1/2| ≤
      (1-z)/(2*(1+z)) := by
  have massnn (b : Bool) : 0 ≤ mass E h b z := by
    apply Finset.sum_nonneg
    intro x _
    split <;> positivity
  rw [leaf_mixture]
  apply mixture_bound (massnn _) (massnn _) _ hz.le hz'
  rw [mass_total]
  exact Gibbs.partition_pos _ hz

/-- Holding all other spins fixed pairs the two leaf sectors bijectively. -/
def repin (i : Fin v) (m : ℕ) (a b : Bool) : Sector i m a ≃ Sector i m b where
  toFun x := ⟨Function.update x.val (.horizontal i 0) b, Function.update_self ..⟩
  invFun x := ⟨Function.update x.val (.horizontal i 0) a, Function.update_self ..⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases eq : j = .horizontal i 0
    · subst j; simp [x.property]
    · simp [Function.update_of_ne eq]
  right_inv x := by
    apply Subtype.ext
    funext j
    by_cases eq : j = .horizontal i 0
    · subst j; simp [x.property]
    · simp [Function.update_of_ne eq]

def neighbor (i : Fin v) (hm : 0 < m) (x : Sector i m false) : Bool :=
  x.val (.horizontal i (Fin.succ ⟨0, hm⟩))

def background (D : Problem v m) (i : Fin v) (hm : 0 < m) (x : Sector i m false) : ℕ :=
  ∑ f ∈ Finset.univ.erase (Term.horizontal i ⟨0, hm⟩), if check D x.val f=false then 1 else 0

/-- All terms except the incident equality survive a leaf intervention unchanged. -/
theorem cost_repin (D : Problem v m) (i : Fin v) (hm : 0 < m) (b : Bool) (x : Sector i m false) :
    sectorCost D i b (repin i m false b x) =
      leafEnergy (background D i hm) (neighbor i hm) b x := by
  let edge : Term v m := .horizontal i ⟨0,hm⟩
  let y := repin i m false b x
  let bad (s : State v m) (f : Term v m) : ℕ := if check D s f = false then 1 else 0
  change (Finset.univ.filter (fun f => check D y.val f = false)).card = _
  rw [Finset.card_filter]
  change ∑ f, bad y.val f = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ edge)]
  have rest : ∀ f ∈ Finset.univ.erase edge, bad y.val f = bad x.val f := by
    intro f hf
    have ne := (Finset.mem_erase.mp hf).1
    have eq : check D y.val f = check D x.val f := by
      apply check_local
      intro j hj
      have distinct : j ≠ .horizontal i 0 := by
        rintro rfl
        exact ne ((boundary_incident_iff D hm i f).mp hj)
      exact Function.update_of_ne distinct _ _
    simp [bad, eq]
  rw [Finset.sum_congr rfl rest]
  have nn : (Bit.horizontal i (Fin.succ (⟨0,hm⟩:Fin m)) : Bit v m) ≠ .horizontal i 0 := by simp
  have ev : check D y.val edge = (b == neighbor i hm x) := by
    change (y.val (.horizontal i 0) == y.val (.horizontal i (Fin.succ (⟨0,hm⟩:Fin m)))) = _
    rw [y.property]
    simp only [y, repin, Equiv.coe_fn_mk, Function.update_of_ne nn, neighbor]
  have cost : bad y.val edge = HotChain.mismatch b (neighbor i hm x) := by
    simp only [bad, ev]
    cases b <;> cases neighbor i hm x <;> decide
  rw [cost]
  rfl

def population (D : Problem v m) (i : Fin v) (z : ℚ) :=
  ReferenceReadout.occupancy (sectorCost D i false) (sectorCost D i true) z

theorem grid_leaf (D : Problem v m) (i : Fin v) (hm : 0 < m) (z : ℚ) :
    population D i z = ReferenceReadout.occupancy (leafEnergy (background D i hm) (neighbor i hm) false)
      (leafEnergy (background D i hm) (neighbor i hm) true) z := by
  have weights (b : Bool) : Gibbs.partition (sectorCost D i b) z =
      Gibbs.partition (leafEnergy (background D i hm) (neighbor i hm) b) z := by
    unfold Gibbs.partition
    rw [← (repin i m false b).sum_comp (fun s => z^sectorCost D i b s)]
    simp only [cost_repin D i hm]
  simp only [population, ReferenceReadout.occupancy, weights]

/-- With the readout spin removed, the neighbor's occupation determines its exact bias. -/
theorem grid_centered (D : Problem v m) (i : Fin v) (hm : 0 < m) {z : ℚ} (hz : 0 < z) :
    population D i z - 1/2 = (1-z)/(1+z) *
      (mass (background D i hm) (neighbor i hm) true z / Gibbs.partition (background D i hm) z - 1/2) := by
  rw [grid_leaf D i hm, leaf_mixture, centered (by rw [mass_total]; exact Gibbs.partition_pos _ hz) hz.le,
    mass_total]

theorem grid_radix_bound (D : Problem v m) (i : Fin v) (hm : 0 < m) {q : ℕ} (hq : 1 < q) :
    |population D i (HotReadout.fugacity q) - 1/2| ≤ 1/(2*(2*(q:ℚ)-1)) := by
  have qpos : 0 < q := by omega
  have qrat : (1:ℚ) < q := by exact_mod_cast hq
  have fug : 0 < HotReadout.fugacity q := by
    unfold HotReadout.fugacity
    exact div_pos (by exact_mod_cast (show 0 < q-1 by omega)) (by exact_mod_cast qpos)
  rw [grid_leaf D i hm]
  apply (leaf_bound _ _ fug (HotReadout.fugacity_mem qpos).2).trans_eq
  have qne : (q:ℚ) ≠ 0 := by linarith
  have sub : 1-HotReadout.fugacity q = 1/(q:ℚ) := by rw [HotReadout.fugacity_eq qpos]; ring
  have add : 1+HotReadout.fugacity q = (2*(q:ℚ)-1)/q := by
    rw [HotReadout.fugacity_eq qpos]
    field_simp
    ring
  rw [sub, add, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ qne _ _

def fixedPopulation (D : Problem v m) (i : Fin v) (n : ℕ) :=
  population D i (HotReadout.fugacity (FixedBathWire.radix n))

theorem fixed_center (D : Problem v m) (i : Fin v) (hm : 0 < m) (n : ℕ) :
    |fixedPopulation D i n - 1/2| ≤ 1/(2*(3:ℚ)^(n+1)) := by
  have eq : 2*(FixedBathWire.radix n:ℚ) = 3^(n+1)+1 := by
    exact_mod_cast FixedBathWire.twice_radix n
  simpa only [fixedPopulation, eq, add_sub_cancel_right] using
    grid_radix_bound D i hm (FixedBathWire.radix_gt n)

/-- The actual fixed-bath partition over all base spins and all auxiliary wires. -/
def fails (D : Problem v m) (i : Fin v) (b : Bool) (s : Sector i m b) (f : Term v m) :=
  !(check D s.val f)

def decoratedPopulation (D : Problem v m) (i : Fin v) (n : ℕ) :=
  ReferenceReadout.occupancy (ChainDecoration.decoratedEnergy n (fails D i false))
    (ChainDecoration.decoratedEnergy n (fails D i true)) (1/2)

theorem decorated_eq (D : Problem v m) (i : Fin v) (n : ℕ) :
    decoratedPopulation D i n = fixedPopulation D i n := by
  have factor (b : Bool) : ChainDecoration.baseEnergy (fails D i b) = sectorCost D i b := by
    funext s
    rw [ChainDecoration.base_eq_card]
    simp [fails, sectorCost, energy]
  simp only [decoratedPopulation, ChainDecoration.occupancy_eq, factor, fixedPopulation, population]

/-- The center bound applies to the decorated equilibrium marginal for a verifier CNF. -/
theorem verifier_center (F : LocalReferenceSpin.Formula v) (n : ℕ) :
    |decoratedPopulation (PlanarVerifierReadout.problem F) (PlanarVerifierReadout.refRow F) n - 1/2| ≤
      1/(2*(3:ℚ)^(n+1)) := by
  rw [decorated_eq]
  exact fixed_center _ _ (PlanarVerifierReadout.columns_pos F) n

def rate (D : Problem v m) (i : Fin v) (n : ℕ) : ℝ := (decoratedPopulation D i n : ℚ)

theorem rate_center (D : Problem v m) (i : Fin v) (hm : 0 < m) {n l : ℕ} (len : n ≤ l) :
    |rate D i l - 1/2| ≤ (1/(3:ℝ)^(n+1))/2 := by
  have h := Rat.cast_le (K := ℝ) |>.mpr (fixed_center D i hm l)
  calc |rate D i l - 1/2| ≤ 1/(2*(3:ℝ)^(l+1)) := by
         simpa [rate, decorated_eq] using h
       _ ≤ 1/(2*(3:ℝ)^(n+1)) := by
         apply one_div_le_one_div_of_le (by positivity)
         exact mul_le_mul_of_nonneg_left
           (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.add_le_add_right len 1)) (by norm_num)
       _ = _ := by rw [div_div, mul_comm]

theorem pair_gap (D : Problem v m) (i : Fin v) (hm : 0 < m)
    (D' : Problem v' m') (i' : Fin v') (hm' : 0 < m') {n l r : ℕ} (hl : n ≤ l) (hr : n ≤ r) :
    |rate D i l - rate D' i' r| ≤ 1/(3:ℝ)^(n+1) := by
  have diff := abs_sub_le (rate D i l) (1/2) (rate D' i' r)
  rw [abs_sub_comm (1/2) (rate D' i' r)] at diff
  linarith only [diff, rate_center D i hm hl, rate_center D' i' hm' hr]

open ThermalShotNoise Precision

private theorem geom_band {lo hi x y : ℝ} (hlo : 0 ≤ lo)
    (xmem : x ∈ Set.Icc lo hi) (ymem : y ∈ Set.Icc lo hi) :
    Real.sqrt x * Real.sqrt y ∈ Set.Icc lo hi := by
  have xnn := hlo.trans xmem.1
  have ynn := hlo.trans ymem.1
  rw [← Real.sqrt_mul xnn]
  constructor
  · calc lo = Real.sqrt (lo^2) := (Real.sqrt_sq hlo).symm
         _ ≤ Real.sqrt (x*y) := Real.sqrt_le_sqrt (by
           rw [sq]; exact mul_le_mul xmem.1 ymem.1 hlo xnn)
  · calc Real.sqrt (x*y) ≤ Real.sqrt (hi^2) := Real.sqrt_le_sqrt (by
           rw [sq]; exact mul_le_mul xmem.2 ymem.2 ynn (xnn.trans xmem.2))
         _ = hi := Real.sqrt_sq (xnn.trans xmem.2)

/-- A symmetric interval of width g bounds the square-root wedge by g.
This keeps the full cross factor in the transcript inequality. -/
theorem interval_budget {p r g : ℝ} (hg' : g < 1)
    (hp : |p-1/2| ≤ g/2) (hr : |r-1/2| ≤ g/2) {t : ℕ}
    (bound : cross p r ^ 2 ≤ 9*t*(p-r)^2) : 1 ≤ 9*(t:ℝ)*g^2 := by
  let lo := (1-g)/2
  let hi := (1+g)/2
  have low : 0 < lo := by dsimp [lo]; linarith
  have mem (x : ℝ) (h : |x-1/2| ≤ g/2) : x ∈ Set.Icc lo hi ∧ 1-x ∈ Set.Icc lo hi := by
    obtain ⟨a,b⟩ := abs_le.mp h
    dsimp [lo, hi]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨pm, pc⟩ := mem p hp
  obtain ⟨rm, rc⟩ := mem r hr
  let a := Real.sqrt p * Real.sqrt (1-r)
  let b := Real.sqrt (1-p) * Real.sqrt r
  have ha : a ∈ Set.Icc lo hi := geom_band low.le pm rc
  have hb : b ∈ Set.Icc lo hi := geom_band low.le pc rm
  have width : hi - lo = g := by dsimp [hi,lo]; ring
  have wedge : |a-b| ≤ g := abs_le.mpr
    ⟨by linarith only [ha.1, hb.2, width], by linarith only [ha.2, hb.1, width]⟩
  have co : 0 < cross p r := add_pos (low.trans_le ha.1) (low.trans_le hb.1)
  have iden : (a-b)*cross p r = p-r := by
    change (a-b)*(a+b) = p-r
    rw [show (a-b)*(a+b) = a^2-b^2 by ring]
    simp only [a,b,mul_pow, Real.sq_sqrt (low.le.trans pm.1), Real.sq_sqrt (low.le.trans pc.1),
      Real.sq_sqrt (low.le.trans rm.1), Real.sq_sqrt (low.le.trans rc.1)]
    ring
  have d : |p-r| ≤ g*cross p r := by
    rw [← iden, abs_mul, abs_of_pos co]
    exact mul_le_mul_of_nonneg_right wedge co.le
  have dsq := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs, mul_pow] at dsq
  apply (le_of_mul_le_mul_right _ (sq_pos_of_pos co))
  calc 1*cross p r^2 ≤ 9*(t:ℝ)*(p-r)^2 := by simpa using bound
       _ ≤ 9*(t:ℝ)*(g^2*cross p r^2) := mul_le_mul_of_nonneg_left dsq (by positivity)
       _ = _ := by ring

private theorem probability {x g : ℝ} (hg : g < 1) (h : |x-1/2| ≤ g/2) : x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

private theorem width_lt_one (n : ℕ) : 1/(3:ℝ)^(n+1) < 1 :=
  (div_lt_one (by positivity)).2 (one_lt_pow₀ (by norm_num) (by omega))

private theorem denominator_budget {n t : ℕ} {p r : ℝ}
    (hp : |p-1/2| ≤ (1/(3:ℝ)^(n+1))/2) (hr : |r-1/2| ≤ (1/(3:ℝ)^(n+1))/2)
    (bound : cross p r^2 ≤ 9*t*(p-r)^2) : 9^(n+1) ≤ 9*t := by
  have h := interval_budget (width_lt_one n) hp hr bound
  have dsq : ((3:ℝ)^(n+1))^2 = (9:ℝ)^(n+1) := by
    rw [← pow_mul, Nat.mul_comm (n+1) 2, pow_mul]
    norm_num
  rw [div_pow, one_pow, mul_one_div, dsq, one_le_div (by positivity)] at h
  exact_mod_cast h

/-- Arbitrary randomized postprocessing of t independent, unpinned leaf outcomes.
The two grids and wire lengths may differ. -/
theorem shot_budget (D : Problem v m) (i : Fin v) (hm : 0 < m)
    (D' : Problem v' m') (i' : Fin v') (hm' : 0 < m') {n l r t : ℕ}
    (hl : n ≤ l) (hr : n ≤ r) (test : ShotTest t)
    (yes : 2/3 ≤ test.accept (rate D i l)) (no : test.accept (rate D' i' r) ≤ 1/3) :
    9^(n+1) ≤ 9*t := by
  have small := width_lt_one n
  have p := rate_center D i hm hl
  have r' := rate_center D' i' hm' hr
  exact denominator_budget p r' (classical_bound (probability small p) (probability small r') test yes no)

/-- Independent samples of the reference lamp, using the calibrated wire length for each input. -/
theorem calibrated_budget (F : LocalReferenceSpin.Formula v) (G : LocalReferenceSpin.Formula v')
    (w : ℕ) {t : ℕ} (test : ShotTest t)
    (yes : 2/3 ≤ test.accept (FixedBathVerifier.population F
      (FixedBathVerifier.length w (PlanarVerifierReadout.maxEnergy F)) : ℚ))
    (no : test.accept (FixedBathVerifier.population G
      (FixedBathVerifier.length w (PlanarVerifierReadout.maxEnergy G)) : ℚ) ≤ 1/3) :
    9^(w+1) ≤ t := by
  have le (C : ℕ) : w+1 ≤ FixedBathVerifier.length w C := le_max_left _ _
  have h := shot_budget (PlanarVerifierReadout.problem F) (PlanarVerifierReadout.refRow F)
    (PlanarVerifierReadout.columns_pos F) (PlanarVerifierReadout.problem G) (PlanarVerifierReadout.refRow G)
    (PlanarVerifierReadout.columns_pos G) (le _) (le _) test yes no
  rw [pow_succ] at h
  omega

open QuantumReadout in
/-- If the source supplies independent clean square-root encodings of that one bit,
a joint projective measurement after one common isometry obeys the same bound. -/
theorem clean_copy_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : Problem v m) (i : Fin v) (hm : 0 < m) (D' : Problem v' m') (i' : Fin v') (hm' : 0 < m')
    {n l r t : ℕ} (hl : n ≤ l) (hr : n ≤ r) (U : Register t →ₗᵢ[ℂ] E) (S : Submodule ℂ E)
    [S.HasOrthogonalProjection] (yes : 2/3 ≤ yesProbability S (U (copies (rate D i l) t)))
    (no : yesProbability S (U (copies (rate D' i' r) t)) ≤ 1/3) : 9^(n+1) ≤ 9*t := by
  have small := width_lt_one n
  have p := rate_center D i hm hl
  have r' := rate_center D' i' hm' hr
  exact denominator_budget p r' (collective_bound (probability small p) (probability small r') U S yes no)

end PhysicalPnp.PlanarLeafNoise
