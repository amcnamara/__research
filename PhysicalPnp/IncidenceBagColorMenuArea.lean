import PhysicalPnp.IncidenceBagColorMenuInstrument
import PhysicalPnp.AreaSimulation

/-! The basis of the retained quantum register consists of the allowed
records of an actual finite region of the calibrated one-axis lattice.
Any density matrix on that basis and any adaptive finite readout are
permitted. A surface-area inequality in nats follows for full witnesses. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum.Area
open QuantumSearchMixedAdvice (Density)
open AreaSimulation (Point records boundary indices)
noncomputable section

abbrev Basis (S : Type) [Fintype S] [DecidableEq S] (R : Finset Point) := ↥(records S R)
def entropy (R : Finset Point) (planck faceArea : ℝ) := (boundary R).card*faceArea/(4*planck)

theorem surface (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (R : Finset Point)
    (hp : 0<planck) (hc : planck*Real.log (Fintype.card S)≤faceArea)
    (d : Read (Basis S R) t q (identity (Basis S R))) (send : Bits k→Density (Basis S R)) :
    average d send ≤ min 1 (Real.exp (entropy R planck faceArea)*2^q*t/2^k) := by
  have positive : 0<((records S R).card:ℝ) := by
    rw [AreaSimulation.record_count]
    exact_mod_cast pow_pos Fintype.card_pos _
  have bounded : (Fintype.card (Basis S R):ℝ)≤Real.exp (entropy R planck faceArea) :=
    by simpa only [Basis,Fintype.card_coe,entropy] using
      (Real.log_le_iff_le_exp positive).mp (AreaSimulation.records_area S R hp hc)
  apply (average_cap d send).trans
  apply min_le_min_left
  gcongr

theorem certain_area (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (R : Finset Point)
    (hp : 0<planck) (hc : planck*Real.log (Fintype.card S)≤faceArea) (offers : 0<t)
    (d : Read (Basis S R) t q (identity (Basis S R))) (send : Bits k→Density (Basis S R))
    (certain : ∀s,chance d s (send s)=1) :
    (k:ℝ)*Real.log 2 ≤ entropy R planck faceArea + (q:ℝ)*Real.log 2 + Real.log t := by
  have cap:=(surface S R hp hc d send).trans (min_le_right ..)
  have perfect : average d send=1 := by simp [average,certain,Bits]
  rw [perfect,one_le_div₀ (by positivity)] at cap
  have logcap:=Real.log_le_log (by positivity) cap
  rw [Real.log_mul (by positivity) (by exact_mod_cast offers.ne'),
    Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp] at logcap
  exact logcap

theorem binary_exact (R : Finset Point) (q h t : ℕ) :
    let b:=(indices R).card
    ∃ (r : Read (Basis Bool R) t q (identity (Basis Bool R)))
      (send : Bits (b+(q+h)) → Density (Basis Bool R)),
      average r send=((2^b*2^q*min t (2^h):ℕ):ℝ)/2^(b+(q+h)) := by
  let b:=(indices R).card
  let P:=Channel.prefixPlan b q h t
  have same : Fintype.card (Bits b)=Fintype.card (Basis Bool R) := by
    simp [Basis,AreaSimulation.record_count,Bits,b]
  let e:=Fintype.equivOfCardEq same
  let P' : Channel.Protocol (Basis Bool R) q t:=⟨fun x=>e (P.prepare x),fun j=>P.reader (e.symm j)⟩
  have covered : Channel.covered (b+(q+h)) P'=Channel.covered _ P := by
    ext s
    simp [P',Channel.covered,Channel.succeeds]
  exact ⟨classicalRead P',_,(exact_average P').trans (by rw [covered,Channel.exact_prefix])⟩

end
end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Quantum.Area
