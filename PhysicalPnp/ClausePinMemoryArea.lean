import PhysicalPnp.ClausePinMemory
import PhysicalPnp.ClauseTriplePinsBoard
import PhysicalPnp.ClauseTriplePinsBinary
import PhysicalPnp.PlanarCapacity

/-! Log-cardinality and boundary area needed for a reusable exact clamp
reader. The planar corollary uses the record set and fixed face calibration
of the repository's finite-alphabet lattice model. -/
namespace PhysicalPnp.ClausePinMemory

open ClauseTriplePins (reply)

theorem entropy [Fintype M] (s : Capacity.Summary (@reply n k) M) {limit : ℝ}
    (bound : Real.log (Fintype.card M)≤limit) : (n.choose k:ℝ)*Real.log 2≤limit := by
  have card : (2:ℝ)^(n.choose k)≤Fintype.card M := by exact_mod_cast states s
  have logBound := Real.log_le_log (pow_pos (by norm_num : 0<(2:ℝ)) _) card
  rw [Real.log_pow] at logBound
  exact logBound.trans bound

theorem area [Fintype M] (s : Capacity.Summary (@reply n k) M) {surface planck : ℝ}
    (hp : 0<planck) (cap : Real.log (Fintype.card M)≤surface/(4*planck)) :
    ((n.choose k:ℝ)*Real.log 2)*(4*planck)≤surface :=
  (le_div_iff₀ (by positivity : 0<4*planck)).1 (entropy s cap)

theorem planar_area (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (region : Finset AreaSimulation.Point)
    (reader : Capacity.Summary (@reply n k) ↥(PlanarCapacity.records A region)) {planck faceArea : ℝ}
    (positive : 0<planck) (calibrated : 2*planck*Real.log (Fintype.card A)≤faceArea) :
    ((n.choose k:ℝ)*Real.log 2)*(4*planck)≤(AreaSimulation.boundary region).card*faceArea := by
  apply area reader positive
  simpa only [Fintype.card_coe] using PlanarCapacity.area_cap A region positive calibrated

theorem hundred_choose : Nat.choose 100 3=161700 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem hundred_exact (bits : ℕ) : Capacity.Fits (@reply 100 3) bits ↔ 161700≤bits := by
  rw [fits_iff,hundred_choose]

/-- Each binary lane can deliver at most one retained bit per clock. -/
theorem hundred_serial (lanes ticks : ℕ) (reader : Capacity.Summary (@reply 100 3) (Word (lanes*ticks))) :
    161700≤lanes*ticks := (hundred_exact _).1 ⟨reader⟩

theorem hundred_address_iff (back : ℕ) : OneReply 100 3 back ↔ 18≤back := by
  rw [one_reply_iff,hundred_choose]
  constructor
  · intro count
    by_contra! small
    have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show back≤17 by omega)
    norm_num at pow
    omega
  · intro large
    exact (show 161700≤2^18 by decide).trans (Nat.pow_le_pow_right (by decide) large)

theorem hundred_feedback : OneReply 100 3 18 ∧ ¬OneReply 100 3 17 := by
  rw [hundred_address_iff,hundred_address_iff]
  decide

/-- The observable may check for a zero-energy configuration on the
existing parity board after setting exactly the three named data spins
to false. The preparation may inspect the complete programmed board. -/
theorem physical_states {M : Type*} [Fintype M] (store : ClauseTriplePins.Program n 3→M)
    (read : M→ClauseTriplePins.Position n 3→Bool)
    (ok : ∀P s,read (store P) s=true ↔ ClauseTriplePins.BoardFeasible P s.val) :
    2^(n.choose 3)≤Fintype.card M :=
  prepared_states store read (fun P s=>(ok P s).trans (ClauseTriplePins.board_iff P s.val))

theorem binary_board_states {M : Type*} [Fintype M]
    (prepare : (ClauseTriplePins.Binary.Site n→Bool)→M) (read : M→ClauseTriplePins.Position n 3→Bool)
    (correct : ∀P s,read (prepare (ClauseTriplePins.Binary.settings P)) s=true ↔
      ClauseTriplePins.Binary.FeasibleAt n (ClauseTriplePins.Binary.settings P) s.val) :
    2^(n.choose 3)≤Fintype.card M :=
  prepared_states (fun P=>prepare (ClauseTriplePins.Binary.settings P)) read
    (fun P s=>(correct P s).trans ((ClauseTriplePins.Binary.query P s).trans (ClauseTriplePins.query_iff P s).symm))

end PhysicalPnp.ClausePinMemory
