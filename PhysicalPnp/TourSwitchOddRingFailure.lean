import PhysicalPnp.TourSwitchHybridFailure
import PhysicalPnp.TourSwitchOddRingRaw

/-! On every ordering of an odd ring, the measured width exceeds its
long-switch count. A NO ring therefore exhausts the actual enumeration.
The statement allows arbitrary vertex names and arbitrary base matchings. -/
namespace PhysicalPnp.TourSwitchOddRing
open TourSwitchRawBranch (Hamiltonian)
open TourSwitchParse (Represents)

theorem failed_encoded_floor (e : Fin (n+1) ≃ Vertex m) (p : Base m)
    (no : ¬Hamiltonian (matrix e p)) (hint : Option (List ℕ)) :
    TourSwitchBranch.failureFloor (n+1) (side m) ≤
      (TourSwitchHybrid.reportWith hint (TourSwitchWord.encode (matrix e p))).work := by
  let w := TourSwitchWord.encode (matrix e p)
  have dim : TourSwitchWord.side w.length = n+1 := by simp [w]
  obtain ⟨B, found⟩ := Option.isSome_iff_exists.mp ((TourSwitchParse.parse_isSome (n+1) w).mpr
    ⟨TourSwitchWord.encode_length _, by simpa only [w,TourSwitchWord.matrix_encode] using regular e p⟩)
  have spec : Represents B (matrix e p) := by
    simpa only [w,TourSwitchWord.matrix_encode] using TourSwitchParse.parse_spec _ _ B found
  let D := B.directory
  let order := TourSwitchFrontier.orderFor D hint
  let width := TourSwitchFrontier.width (TourSwitchFrontier.groups D order)
  have measured := TourSwitchHybrid.measure_parsed hint w B found
  have count : B.large.length = side m := (directory_counts D e p spec).1
  rw [count] at measured
  have choice : side m < width := lt_of_lt_of_le (show side m < 2*side m-1 by unfold side; omega)
    (all_orders D e p spec order (TourSwitchFrontier.orderFor_perm D hint))
  have miss : (TourSwitchHybrid.solveWith hint w).isSome=false := by
    apply Bool.eq_false_iff.mpr
    rw [TourSwitchHybrid.solveWith_eq, dim]
    intro hit
    have result := (TourSwitchHybrid.candidate_complete hint (n+1) w).mp hit
    exact no (by simpa only [w, TourSwitchWord.matrix_encode] using result.2.2)
  simpa only [dim] using TourSwitchHybrid.failed_enumeration_floor hint w ⟨side m,width⟩ measured choice miss

theorem failed_encoded_work (e : Fin (n+1) ≃ Vertex m) (p : Base m)
    (no : ¬Hamiltonian (matrix e p)) (hint : Option (List ℕ)) :
    2^(side m) ≤ (TourSwitchHybrid.reportWith hint (TourSwitchWord.encode (matrix e p))).work := by
  apply le_trans _ (failed_encoded_floor e p no hint)
  unfold TourSwitchBranch.failureFloor
  omega

/-- The connected transposition NO file has exactly s⁴ bits for s=2m+3.
Its hybrid reader pays for all 2^s leaves under every optional ordering. -/
theorem transposition_no_work (m : ℕ) (hint : Option (List ℕ)) :
    TourSwitchBranch.failureFloor (size m) (side m) ≤
      (TourSwitchHybrid.reportWith hint (word m false)).work :=
  failed_encoded_floor (number m) (base m false) (fun h => Bool.noConfusion ((matched _ false).mp h)) hint

end PhysicalPnp.TourSwitchOddRing
