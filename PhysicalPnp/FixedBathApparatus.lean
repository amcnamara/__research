import PhysicalPnp.FixedBathVerifier
import PhysicalPnp.DecoratedLayout

/-! A fixed-bath verifier read on its physical rectangle. The bijection used to
place the chains preserves both the complete energy and the selected boundary bit. -/

namespace PhysicalPnp.FixedBathApparatus

open AreaSimulation PlanarCapacity
open LocalReferenceSpin (Formula)
open PlanarVerifierReadout (rows columns refRow problem maxEnergy)
open FixedBathVerifier (Side Terms)
open DecoratedLayout (Configuration Field Rectangle Spin Track)

private def unpin (F : Formula d) (n : ℕ) :
    (Σ b : Bool, Side F b × ChainDecoration.Aux (Terms F) n) ≃ Field (rows F) (columns F) n where
  toFun z := (z.2.1.val,z.2.2)
  invFun z := ⟨z.1 (.horizontal (refRow F) 0),⟨z.1,rfl⟩,z.2⟩
  left_inv := by rintro ⟨b,⟨s,h⟩,x⟩; subst b; rfl
  right_inv _ := rfl

def placeSector (F : Formula d) (n : ℕ) :=
  (unpin F n).trans (DecoratedLayout.layoutEquiv (rows F) (columns F) n)

private theorem split_sum (F : Formula d) (n : ℕ) (g : Configuration (rows F) (columns F) n → ℚ) :
    (∑ s, g s) =
      (∑ z : Side F false × ChainDecoration.Aux (Terms F) n, g (placeSector F n ⟨false,z⟩)) +
      (∑ z : Side F true × ChainDecoration.Aux (Terms F) n, g (placeSector F n ⟨true,z⟩)) := by
  rw [← (placeSector F n).sum_comp g,Fintype.sum_sigma,Fintype.sum_bool]
  exact add_comm _ _

theorem placed_energy (F : Formula d) (n : ℕ) (b : Bool) (s : Side F b × ChainDecoration.Aux (Terms F) n) :
    DecoratedLayout.energy (problem F) n (placeSector F n ⟨b,s⟩) = ChainDecoration.decoratedEnergy n (FixedBathVerifier.bad F b) s :=
  DecoratedLayout.layout_energy (problem F) n (s.1.val,s.2)

def lamp (F : Formula d) (n : ℕ) (s : Configuration (rows F) (columns F) n) : ℚ :=
  if DecoratedLayout.base s (.horizontal (refRow F) 0) then 1 else 0

theorem placed_lamp (F : Formula d) (n : ℕ) (b : Bool) (s : Side F b × ChainDecoration.Aux (Terms F) n) :
    lamp F n (placeSector F n ⟨b,s⟩) = if b then 1 else 0 := by
  change (if s.1.val (.horizontal (refRow F) 0) then (1:ℚ) else 0) = _
  rw [s.1.property]

/-- The expectation of the physical boundary bit in the unpinned model. Radix two
is the same microscopic fugacity 1/2 at every system size. -/
def population (F : Formula d) (n : ℕ) :=
  HotSampling.thermal (DecoratedLayout.energy (problem F) n) 2 (lamp F n)

theorem end_spin (F : Formula d) (n : ℕ) : population F n = FixedBathVerifier.population F n := by
  let E := DecoratedLayout.energy (problem F) n
  let z := HotReadout.fugacity 2
  change (∑ s, z^E s * lamp F n s) / (∑ s, z^E s) = _
  rw [split_sum F n (fun s => z^E s * lamp F n s),split_sum F n (fun s => z^E s)]
  simp only [E,placed_lamp,placed_energy,Bool.false_eq_true,if_false,if_true,mul_zero,mul_one,
    Finset.sum_const_zero,zero_add]
  rfl

def address (D : PlanarSpinGrid.Problem v m) (n : ℕ) (s : Spin v m n) : Column × Track :=
  let p := DecoratedLayout.place D s
  ((p.1.val,p.2.val),DecoratedLayout.track s)

theorem address_injective (D : PlanarSpinGrid.Problem v m) (n : ℕ) : Function.Injective (address D n) := by
  intro a b h
  have row := congrArg (fun u : Column × Track => u.1.1) h
  have col := congrArg (fun u : Column × Track => u.1.2) h
  apply DecoratedLayout.layout_injective D n
  exact Prod.ext (Prod.ext (Fin.ext (Int.ofNat_inj.mp row)) (Fin.ext (Int.ofNat_inj.mp col)))
    (congrArg (fun u : Column × Track => u.2) h)

/-- Record every original and auxiliary spin, with false in the unused slots. -/
def display (D : PlanarSpinGrid.Problem v m) (s : Configuration v m n) (p : Column) (k : Track) :=
  decide (∃ b : Spin v m n, address D n b=(p,k) ∧ s b=true)

theorem read_cell (D : PlanarSpinGrid.Problem v m) (s : Configuration v m n) (b : Spin v m n) :
    display D s (address D n b).1 (address D n b).2 = s b := by
  apply Bool.eq_iff_iff.mpr
  simp only [display,decide_eq_true_eq,Prod.mk.eta]
  exact ⟨fun ⟨a,e,h⟩ => address_injective D n e ▸ h,fun h => ⟨b,rfl,h⟩⟩

def observations (D : PlanarSpinGrid.Problem v m) (n : ℕ) (R : Finset Point) : Finset (R → Option (Track → Bool)) :=
  Finset.univ.image (fun s : Configuration v m n => fun p : R =>
    if p.val.2.2=0 then some (display D s (column p.val)) else none)

theorem entropy (D : PlanarSpinGrid.Problem v m) (n : ℕ) (R : Finset Point) {planck faceArea : ℝ}
    (hp : 0<planck) (scale : 2*planck*Real.log 4096 ≤ faceArea) :
    Real.log (observations D n R).card ≤ (boundary R).card*faceArea/(4*planck) := by
  have positive : 0<(observations D n R).card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ : Spin v m n => false))⟩
  have subset : observations D n R ⊆ PlanarCapacity.records (Track → Bool) R := by
    rintro x hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    exact PlanarCapacity.snapshot _ R (display D s)
  have bound := Real.log_le_log (by exact_mod_cast positive : 0<((observations D n R).card:ℝ))
    (by exact_mod_cast Finset.card_le_card subset : ((observations D n R).card:ℝ)≤(PlanarCapacity.records (Track → Bool) R).card)
  apply bound.trans (PlanarCapacity.area_cap _ _ hp ?_)
  have tracks : Fintype.card Track=12 := by decide
  simpa [Fintype.card_fun,tracks] using scale

theorem verifier_area (V : Machine) (s p : Polynomial ℕ) (x : Word) :
    let w := s.eval x.length
    let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
    let n := FixedBathVerifier.length w (maxEnergy F)
    let r := PlanarVerifierReadout.resourcePolynomial V s p
    Fintype.card (Rectangle (rows F) (columns F) n) ≤ (r*(s+1+2*r+1)).eval x.length := by
  let w := s.eval x.length
  let F := ParsimoniousCNF.verifierCNF V x w (p.eval x.length)
  let r := (PlanarVerifierReadout.resourcePolynomial V s p).eval x.length
  have cap := PlanarVerifierReadout.verifier_resources V s p x
  have cells : (rows F+1)*(columns F+1) ≤ r := (PlanarSpinGrid.grid_area _ _).symm.le.trans cap.1
  have terms : maxEnergy F ≤ r := (PlanarSpinGrid.term_count _ _).symm.le.trans cap.2.1
  have len := (FixedBathVerifier.calibration w (maxEnergy F)).2.2
  have long : FixedBathVerifier.length w (maxEnergy F)+1 ≤ w+1+2*r+1 := by omega
  dsimp only
  rw [DecoratedLayout.area,← Nat.mul_assoc]
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat,r,w,F] using
    Nat.mul_le_mul cells long

/-- One model obeys the regional record bound and supports the fixed-temperature
end-spin readout. The digital error guarantee is an explicit measurement input. -/
theorem realization (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    {planck faceArea : ℝ} (hp : 0<planck) (scale : 2*planck*Real.log 4096 ≤ faceArea) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    let n := FixedBathVerifier.length w (maxEnergy F)
    (∀ R : Finset Point, Real.log (observations (problem F) n R).card ≤ (boundary R).card*faceArea/(4*planck)) ∧
    ∀ ticks : ℤ, let h := 2*FixedBathVerifier.recordBits F n+3
      |population F n-RationalReconstruction.dyadic ticks h| ≤ 1/(2:ℚ)^h →
      FixedBathVerifier.readTicks F w ticks = some (Fintype.card (Thermal.AcceptingCertificates V x w t)) := by
  dsimp only
  refine ⟨fun R => entropy _ _ R hp scale,?_⟩
  intro ticks
  rw [end_spin]
  exact FixedBathVerifier.verifier_reading V x w t total ticks

end PhysicalPnp.FixedBathApparatus
