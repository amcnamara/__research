import PhysicalPnp.FixedBathApparatus

/-! Stability of a normalized one-spin probability when different microscopic
penalties have independent calibration errors. All weights below are rational. -/

namespace PhysicalPnp.BathCalibration

variable {A I : Type*} [Fintype A]

def probability (lit : A → Bool) (mass : A → ℚ) :=
  (∑ a, if lit a then mass a else 0) / ∑ a, mass a

def factor (bad : A → Bool) (z : ℚ) (a : A) : ℚ := if bad a then z else 1

private def quadrant (mass : A → ℚ) (lit bad : A → Bool) (l b : Bool) :=
  ∑ a, if lit a=l ∧ bad a=b then mass a else 0

private theorem quadrant_nonneg {mass : A → ℚ} (pos : ∀ a, 0<mass a) (lit bad : A → Bool) (l b : Bool) :
    0 ≤ quadrant mass lit bad l b := Finset.sum_nonneg fun a _ => by split <;> simp [(pos a).le]

private theorem split_mass (mass : A → ℚ) (lit bad : A → Bool) (z : ℚ) :
    let c := quadrant mass lit bad
    (∑ a, mass a*factor bad z a) = (c true false+c false false)+z*(c true true+c false true) ∧
    (∑ a, if lit a then mass a*factor bad z a else 0) = c true false+z*c true true := by
  dsimp only
  constructor <;> simp only [quadrant,Finset.mul_sum,← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;>
    intro a _ <;> cases l : lit a <;> cases b : bad a <;> simp [l,b,factor,mul_comm]

private theorem fraction_step (A B C D z v : ℚ) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D)
    (hz : 1/4≤z) (hv : 1/4≤v) (pz : 0<A+C+z*(B+D)) (pv : 0<A+C+v*(B+D)) :
    |(A+z*B)/(A+C+z*(B+D))-(A+v*B)/(A+C+v*(B+D))| ≤ |z-v| := by
  let G := A+C
  let H := B+D
  have hg : 0≤G := add_nonneg hA hC
  have hh : 0≤H := add_nonneg hB hD
  have cross : |B*C-A*D| ≤ G*H := by
    dsimp [G,H]
    apply abs_le.mpr
    constructor <;> nlinarith only [mul_nonneg hA hB,mul_nonneg hA hD,mul_nonneg hB hC,mul_nonneg hC hD]
  have lz : G+H/4 ≤ G+z*H := by linarith only [mul_le_mul_of_nonneg_right hz hh]
  have lv : G+H/4 ≤ G+v*H := by linarith only [mul_le_mul_of_nonneg_right hv hh]
  have denom : |B*C-A*D| ≤ (G+z*H)*(G+v*H) :=
    (cross.trans (by nlinarith only [sq_nonneg (G-H/4)] : G*H≤(G+H/4)*(G+H/4))).trans
      (mul_le_mul lz lv (by positivity) pz.le)
  have diff : (A+z*B)/(G+z*H)-(A+v*B)/(G+v*H) =
      ((z-v)*(B*C-A*D))/((G+z*H)*(G+v*H)) := by
    dsimp [G,H]
    field_simp [pz.ne',pv.ne']
    ring
  change |(A+z*B)/(G+z*H)-(A+v*B)/(G+v*H)| ≤ _
  rw [diff,abs_div,abs_mul,abs_of_pos (mul_pos pz pv)]
  exact (div_le_iff₀ (mul_pos pz pv)).mpr (mul_le_mul_of_nonneg_left denom (abs_nonneg _))

omit [Fintype A] in
private theorem factor_pos (bad : A → Bool) {z : ℚ} (hz : 1/4≤z) (a : A) : 0<factor bad z a := by
  unfold factor
  split <;> linarith

theorem one_check [Nonempty A] (mass : A → ℚ) (pos : ∀ a, 0<mass a) (lit bad : A → Bool)
    (z v : ℚ) (hz : 1/4≤z) (hv : 1/4≤v) :
    |probability lit (fun a => mass a*factor bad z a)-probability lit (fun a => mass a*factor bad v a)| ≤ |z-v| := by
  have p (u : ℚ) (h : 1/4≤u) : 0<∑ a, mass a*factor bad u a :=
    Finset.sum_pos (fun a _ => mul_pos (pos a) (factor_pos bad h a)) Finset.univ_nonempty
  have zpos := p z hz
  have vpos := p v hv
  have sz := split_mass mass lit bad z
  have sv := split_mass mass lit bad v
  rw [sz.1] at zpos
  rw [sv.1] at vpos
  rw [probability,probability,sz.1,sz.2,sv.1,sv.2]
  exact fraction_step _ _ _ _ z v (quadrant_nonneg pos ..) (quadrant_nonneg pos ..)
    (quadrant_nonneg pos ..) (quadrant_nonneg pos ..) hz hv zpos vpos

def weights (bad : A → I → Bool) (z : I → ℚ) (J : Finset I) (a : A) :=
  ∏ i ∈ J, factor (fun s => bad s i) (z i) a

/-- The total variation of the unit defect weights bounds the error in any
Boolean observable, irrespective of the number of microscopic configurations. -/
theorem drift [Nonempty A] (lit : A → Bool) (bad : A → I → Bool) (z v : I → ℚ)
    (hz : ∀ i, 1/4≤z i) (hv : ∀ i, 1/4≤v i) (J : Finset I) (mass : A → ℚ) (pos : ∀ a, 0<mass a) :
    |probability lit (fun a => mass a*weights bad z J a) -
      probability lit (fun a => mass a*weights bad v J a)| ≤ ∑ i ∈ J, |z i-v i| := by
  classical
  induction J using Finset.induction_on generalizing mass with
  | empty => simp [weights]
  | @insert i J hi ih =>
    let headMass := fun a => mass a * factor (fun s => bad s i) (z i) a
    let tailMass := fun a => mass a * weights bad v J a
    have tail := ih headMass (fun a => mul_pos (pos a) (factor_pos _ (hz i) a))
    have head := one_check tailMass (fun a => mul_pos (pos a)
      (Finset.prod_pos (fun j _ => factor_pos _ (hv j) a))) lit (fun s => bad s i) _ _ (hz i) (hv i)
    let mid := probability lit (fun a => headMass a*weights bad v J a)
    have bound := (abs_sub_le (probability lit (fun a => headMass a*weights bad z J a)) mid
      (probability lit (fun a => tailMass a*factor (fun s => bad s i) (v i) a)))
    have each : |mid-probability lit (fun a => tailMass a*factor (fun s => bad s i) (v i) a)| ≤ |z i-v i| := by
      simpa [mid,headMass,tailMass,mul_assoc,mul_left_comm,mul_comm] using head
    simpa [mid,headMass,tailMass,weights,hi,mul_assoc,mul_left_comm,mul_comm,add_comm] using
      (bound.trans (add_le_add tail each))

open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns refRow problem maxEnergy)

abbrev Checks (F : Formula d) (n : ℕ) := FixedBathVerifier.Terms F × DecoratedLayout.Bond n

def lit (F : Formula d) (n : ℕ) (a : DecoratedLayout.Configuration (rows F) (columns F) n) :=
  DecoratedLayout.base a (.horizontal (refRow F) 0)

def failed (F : Formula d) (n : ℕ) (a : DecoratedLayout.Configuration (rows F) (columns F) n) (j : Checks F n) :=
  decide (DecoratedLayout.bondCost (problem F) n a j.1 j.2 = 1)

def reading (F : Formula d) (n : ℕ) (z : Checks F n → ℚ) :=
  probability (lit F n) (weights (failed F n) z Finset.univ)

theorem nominal (F : Formula d) (n : ℕ) : reading F n (fun _ => 1/2) = FixedBathApparatus.population F n := by
  let D := problem F
  have elem (a) (j : Checks F n) :
      factor (fun s => failed F n s j) (1/2) a = (1/2:ℚ)^DecoratedLayout.bondCost D n a j.1 j.2 := by
    have cap := DecoratedLayout.unit_cost D n a j.1 j.2
    change (if decide (DecoratedLayout.bondCost D n a j.1 j.2=1) then (1/2:ℚ) else 1) = _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp cap with h|h <;> simp [h]
  have product (a) : weights (failed F n) (fun _ => 1/2) Finset.univ a = (1/2:ℚ)^DecoratedLayout.energy D n a := by
    simp only [weights,elem,Finset.prod_pow_eq_pow_sum,DecoratedLayout.energy,Fintype.sum_prod_type]
  simp only [reading,probability,product,FixedBathApparatus.population,HotSampling.thermal,Gibbs.partition,
    show HotReadout.fugacity 2 = 1/2 by norm_num [HotReadout.fugacity]]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  unfold FixedBathApparatus.lamp lit
  cases DecoratedLayout.base a (.horizontal (refRow F) 0) <;> simp [D]

theorem meter (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) (ticks : ℤ) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    let n := FixedBathVerifier.length w (maxEnergy F)
    let h := 2*FixedBathVerifier.recordBits F n+3
    ∀ z : Checks F n → ℚ, (∀ j, 1/4≤z j) →
      (∑ j, |z j-1/2|) + |reading F n z-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
      FixedBathVerifier.readTicks F w ticks = some (Fintype.card (Thermal.AcceptingCertificates V x w t)) := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x w t
  let n := FixedBathVerifier.length w (maxEnergy F)
  let h := 2*FixedBathVerifier.recordBits F n+3
  intro z hz noise
  have pert := drift (lit F n) (failed F n) z (fun _ => 1/2) hz (fun _ => by norm_num)
    Finset.univ (fun _ => 1) (fun _ => by norm_num)
  have err : |reading F n z-reading F n (fun _ => 1/2)| ≤ ∑ j, |z j-1/2| := by
    simpa only [one_mul,reading] using pert
  rw [nominal,FixedBathApparatus.end_spin,abs_sub_comm (reading F n z)] at err
  apply FixedBathVerifier.verifier_reading V x w t total ticks
  exact (abs_sub_le _ (reading F n z) _).trans ((add_le_add_right err _).trans noise)

end PhysicalPnp.BathCalibration
