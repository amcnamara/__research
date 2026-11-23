import PhysicalPnp.ChainDecoration
import PhysicalPnp.PlanarMeter
import Mathlib.Data.Nat.Log

/-! One temperature for all verifier inputs. Chain length supplies the integer
modulus, and a finite reading of one original spin recovers the witness count. -/

namespace PhysicalPnp.FixedBathVerifier

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns refRow problem maxEnergy)
open ChainDecoration (Aux decoratedEnergy baseEnergy)

abbrev Terms (F : Formula d) := PlanarSpinGrid.Term (rows F) (columns F)
abbrev Side (F : Formula d) (b : Bool) := PlanarSpinGrid.Sector (refRow F) (columns F) b

def bad (F : Formula d) (b : Bool) (s : Side F b) (i : Terms F) : Bool :=
  !(PlanarSpinGrid.check (problem F) s.val i)

theorem base_cost (F : Formula d) (b : Bool) : baseEnergy (bad F b) = PlanarVerifierReadout.cost F b := by
  funext a
  simp [ChainDecoration.base_eq_card,bad,PlanarSpinGrid.sectorCost,PlanarSpinGrid.energy]

/-- The modulus must distinguish every permitted witness count. The high effective
temperature also keeps rejection sampling of the logical variables inexpensive. -/
def length (w C : ℕ) := max (w+1) (Nat.clog 2 (2*C))

theorem calibration (w C : ℕ) :
    2^(w+1) ≤ FixedBathWire.radix (length w C)-1 ∧
    2*C ≤ FixedBathWire.radix (length w C) ∧ length w C ≤ w+1+2*C := by
  have witness := (Nat.pow_le_pow_right (by decide : 0<2)
    (le_max_left (w+1) (Nat.clog 2 (2*C)))).trans (FixedBathWire.radix_lower (length w C))
  have hot := (Nat.le_pow_clog (by decide : 1<2) (2*C)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (w+1) (Nat.clog 2 (2*C))))
  have coarse := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (show 2*C < 2^(2*C) from Nat.lt_two_pow_self).le
  have lower := FixedBathWire.radix_lower (length w C)
  change 2*C ≤ 2^(length w C) at hot
  refine ⟨witness,by omega,?_⟩
  unfold length
  omega

/-- The actual population after including every auxiliary spin, all at fugacity 1/2. -/
def population (F : Formula d) (n : ℕ) :=
  ReferenceReadout.occupancy (decoratedEnergy n (bad F false)) (decoratedEnergy n (bad F true)) (1/2)

theorem population_eq (F : Formula d) (n : ℕ) :
    population F n = ReferenceReadout.occupancy (PlanarVerifierReadout.cost F false)
      (PlanarVerifierReadout.cost F true) (HotReadout.fugacity (FixedBathWire.radix n)) := by
  rw [population,ChainDecoration.occupancy_eq,base_cost,base_cost]

theorem population_mem (F : Formula d) (n : ℕ) : population F n ∈ Set.Icc (0:ℚ) 1 := by
  have off := Gibbs.partition_pos (decoratedEnergy n (bad F false)) (by norm_num : 0<(1/2:ℚ))
  have on := Gibbs.partition_pos (decoratedEnergy n (bad F true)) (by norm_num : 0<(1/2:ℚ))
  rw [population,ReferenceReadout.occupancy]
  exact ⟨div_nonneg on.le (add_pos off on).le,(div_le_one (add_pos off on)).mpr (by linarith)⟩

def read (F : Formula d) (w : ℕ) :=
  let n := length w (maxEnergy F)
  ReferenceReadout.decode (FixedBathWire.radix n-1) (ReferenceReadout.odds (population F n))

theorem count (F : Formula d) (w : ℕ) :
    read F w = Fintype.card (ParsimoniousCNF.Models F) % (FixedBathWire.radix (length w (maxEnergy F))-1) := by
  rw [read,population_eq,ReferenceReadout.read_sectors _ _ (FixedBathWire.radix_gt _)
    (PlanarSpinGrid.sectorCost_le _ _ _) (PlanarSpinGrid.sectorCost_le _ _ _) (PlanarVerifierReadout.off_count F)]
  change Fintype.card (PlanarVerifierReadout.GridGround F true) % _ = _
  rw [PlanarVerifierReadout.on_count]

theorem verifier_count (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    read (ParsimoniousCNF.verifierCNF V x w t) w = Fintype.card (Thermal.AcceptingCertificates V x w t) := by
  let F := ParsimoniousCNF.verifierCNF V x w t
  rw [count,ParsimoniousCNF.model_count V x w t total,Nat.mod_eq_of_lt]
  have bound := Fintype.card_subtype_le
    (fun c : Thermal.Certificate w => (V.run (V.initial x (Thermal.word c)) t).control = .halt true)
  have size := Thermal.certificate_count w
  have modulus := (calibration w (maxEnergy F)).1
  change Fintype.card (Thermal.AcceptingCertificates V x w t) ≤ _ at bound
  change Fintype.card (Thermal.AcceptingCertificates V x w t) < FixedBathWire.radix (length w (maxEnergy F))-1
  omega

theorem macro_rate (F : Formula d) (w : ℕ) :
    1/2 ≤ HotSampling.rate (PlanarSpinGrid.energy (problem F)) (FixedBathWire.radix (length w (maxEnergy F))) := by
  let C := maxEnergy F
  let q := FixedBathWire.radix (length w C)
  have pos : 0<q := Nat.zero_lt_of_lt (FixedBathWire.radix_gt _)
  have rat : 0<(q:ℚ) := by exact_mod_cast pos
  have bound : 2*(C:ℚ) ≤ q := by exact_mod_cast (calibration w C).2.1
  have miss := HotSampling.miss_le (PlanarSpinGrid.energy (problem F)) (PlanarSpinGrid.energy_le _) pos
  change 1-HotSampling.rate _ q ≤ (C:ℚ)/q at miss
  have div : (C:ℚ)/q ≤ 1/2 := (div_le_iff₀ rat).mpr (by linarith)
  change 1/2 ≤ HotSampling.rate _ q
  linarith

/-- Number of microscopic state bits plus number of elementary unit penalties. -/
def recordBits (F : Formula d) (n : ℕ) := Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) +
  n*maxEnergy F + (n+1)*maxEnergy F

private theorem side_count (F : Formula d) :
    Fintype.card (Side F false)+Fintype.card (Side F true) = 2^Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) := by
  have h := Fintype.card_congr (PlanarVerifierReadout.splitSectors (refRow F) (columns F))
  simp only [Fintype.card_sigma,Fintype.sum_bool,PlanarSpinGrid.State,Fintype.card_fun,Fintype.card_bool] at h
  exact (Nat.add_comm _ _).trans h

theorem denominator (F : Formula d) (n : ℕ) : (population F n).den ≤ 2^recordBits F n := by
  have h := ReferencePrecision.denominator (decoratedEnergy n (bad F false)) (decoratedEnergy n (bad F true))
    (by decide : 1<2) (ChainDecoration.energy_le n _) (ChainDecoration.energy_le n _)
  have bath : HotReadout.fugacity 2 = 1/2 := by norm_num [HotReadout.fugacity]
  rw [bath] at h
  simpa only [population,Fintype.card_prod,ChainDecoration.aux_count,← Nat.add_mul,side_count,
    PlanarSpinGrid.term_count,recordBits,maxEnergy,pow_add] using h

def readTicks (F : Formula d) (w : ℕ) (ticks : ℤ) : Option ℕ :=
  let n := length w (maxEnergy F)
  let K := 2^recordBits F n
  (RationalReconstruction.decode K (RationalReconstruction.dyadic ticks (RationalReconstruction.gridBits K))).map
    (fun u => ReferenceReadout.decode (FixedBathWire.radix n-1) (ReferenceReadout.odds u))

theorem verifier_reading (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) (ticks : ℤ) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    let n := length w (maxEnergy F)
    let h := 2*recordBits F n+3
    |population F n-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
      readTicks F w ticks = some (Fintype.card (Thermal.AcceptingCertificates V x w t)) := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x w t
  let n := length w (maxEnergy F)
  have places : RationalReconstruction.gridBits (2^recordBits F n) = 2*recordBits F n+3 := by
    rw [RationalReconstruction.gridBits,Nat.log2_two_pow]
    omega
  intro near
  rw [← verifier_count V x w t total,readTicks]
  have window := RationalReconstruction.decode_grid (population_mem F n).1 (population_mem F n).2 (denominator F n)
    ticks (by simpa only [places] using near)
  rw [window]
  rfl

noncomputable def budget (V : Machine) (s p : Polynomial ℕ) :=
  let r := PlanarVerifierReadout.resourcePolynomial V s p
  let n := s+1+2*r
  r+n*r+(n+1)*r

theorem verifier_budget (V : Machine) (s p : Polynomial ℕ) (x : Word) :
    let w := s.eval x.length
    let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
    recordBits F (length w (maxEnergy F)) ≤ (budget V s p).eval x.length := by
  let w := s.eval x.length
  let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
  let r := (PlanarVerifierReadout.resourcePolynomial V s p).eval x.length
  have lim := PlanarVerifierReadout.verifier_resources V s p x
  have b : Fintype.card (PlanarSpinGrid.Bit (rows F) (columns F)) ≤ r := lim.2.2.1
  have c : maxEnergy F ≤ r := (PlanarSpinGrid.term_count _ _).symm.le.trans lim.2.1
  have len := (calibration w (maxEnergy F)).2.2
  have cap : length w (maxEnergy F) ≤ w+1+2*r := by omega
  have sum := Nat.add_le_add (Nat.add_le_add b (Nat.mul_le_mul cap c)) (Nat.mul_le_mul (Nat.succ_le_succ cap) c)
  simpa only [recordBits,budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat,
    w,F,r,Nat.succ_eq_add_one] using sum

def language (V : Machine) (s p : Polynomial ℕ) : Language := fun x =>
  let w := s.eval x.length
  decide (0 < read (ParsimoniousCNF.verifierCNF V x w (p.eval x.length)) w)

theorem p_equals_np_iff_fixed_bath : PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
    (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (language V s p) := by
  have same (V : Machine) (s p : Polynomial ℕ) (h : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      language V s p = PlanarVerifierReadout.language V s p 0 := by
    funext x
    simp only [language,PlanarVerifierReadout.language,verifier_count V x _ _ (h x),
      PlanarVerifierReadout.verifier_count V x _ _ 0 (h x)]
  rw [PlanarVerifierReadout.p_equals_np_iff_planar 0]
  exact ⟨fun solve V s p h => (same V s p h).symm ▸ solve V s p h,
    fun solve V s p h => same V s p h ▸ solve V s p h⟩

end PhysicalPnp.FixedBathVerifier
