import PhysicalPnp.TourSwitchTranslationHybrid
import PhysicalPnp.TourSwitchTranslationWidths
import PhysicalPnp.TourSwitchOddRingFailure
import PhysicalPnp.OrderedWidthLimits

/-! The original hybrid searches every leaf on these connected NO words.
The signed-layer reader rejects the identical adjacency bits within its
unconditional raw-length polynomial. Both bounds concern the indexed meters. -/
namespace PhysicalPnp.TourSwitchTranslation

theorem reflection_work (m : ℕ) (hint : Option (List ℕ)) :
    let w:=word (matched m false)
    TourSwitchBranch.failureFloor (TourSwitchOddRing.size m) (TourSwitchOddRing.side m) ≤
      (TourSwitchHybrid.reportWith hint w).work := by
  have no : ¬TourSwitchRawBranch.Hamiltonian (matrix (matched m false)) := by
    intro tour
    have hasTour : Tour (matched m false) :=
      (hamiltonian_iff (A:=matrix (matched m false)) (numbering _ _)
        (fun u v=>by simp [matrix])).1 tour
    exact Bool.noConfusion ((matched_tour m false).1 hasTour)
  rw [matched_matrix] at no
  unfold word
  rw [matched_matrix]
  exact TourSwitchOddRing.failed_encoded_floor _ _ no hint

theorem cofinal_work (C d : ℕ) : ∃ threshold,∀ m≥threshold,∀ hint : Option (List ℕ),
    let w:=word (matched m false)
    C*(w.length+1)^d < (TourSwitchHybrid.reportWith hint w).work ∧
      (rawReport w).work≤2500*(w.length+1)^3 ∧ (rawReport w).value=some none := by
  obtain ⟨threshold,big⟩ := OrderedWidthLimits.connected_hybrid C d
  refine ⟨threshold,?_⟩
  intro m hm hint
  have growing := (big m hm false hint).1
  rw [TourSwitchOddRing.hybrid_exponent,TourSwitchOddRing.word_length] at growing
  have lower := reflection_work m hint
  have leaves : 2^(TourSwitchOddRing.side m) ≤ (TourSwitchHybrid.reportWith hint (word (matched m false))).work := by
    unfold TourSwitchBranch.failureFloor at lower
    omega
  refine ⟨?_,raw_polynomial _,matched_no m⟩
  rw [matched_length]
  exact lt_of_lt_of_le growing leaves

/-- A finite comparison obtained from the operation bounds, without
materializing the 17,850,625-bit matrix or enumerating its 2^65 covers. -/
theorem sixty_five (hint : Option (List ℕ)) :
    let w:=word (matched 31 false)
    2700*(rawReport w).work < (TourSwitchHybrid.reportWith hint w).work := by
  have arithmetic : 2700*rawBudget (65^4) (65^2) < TourSwitchBranch.failureFloor (65^2) 65 := by decide
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2700 (matched_work 31 false))
    (lt_of_lt_of_le arithmetic (reflection_work 31 hint))

/-- Both executable readers here decide the same language on every word. -/
theorem combined_cofinal (C d : ℕ) : ∃ threshold,∀ m≥threshold,∀ hint : Option (List ℕ),
    let w:=word (matched m false)
    C*(w.length+1)^d < (TourSwitchHybrid.reportWith hint w).work ∧
      (TourSwitchTranslationHybrid.reportWith hint w).work≤2800*(w.length+1)^3 ∧
      TourSwitchTranslationHybrid.solveWith hint w=none := by
  obtain ⟨threshold,big⟩ := cofinal_work C d
  refine ⟨threshold,?_⟩
  intro m hm hint
  have result:=(big m hm hint)
  have hit:=result.2.2
  rw [rawReport_value] at hit
  exact ⟨result.1,TourSwitchTranslationHybrid.linked_work hint _ (matched_linked m false),
    (TourSwitchTranslationHybrid.chart_no hint _ hit).1⟩

theorem combined_sixty_five (hint : Option (List ℕ)) :
    let w:=word (matched 31 false)
    2700*(TourSwitchTranslationHybrid.reportWith hint w).work < (TourSwitchHybrid.reportWith hint w).work := by
  let w:=word (matched 31 false)
  have hit : read w=some none := (rawReport_value w).symm.trans (matched_no 31)
  change 2700*(TourSwitchTranslationHybrid.reportWith hint w).work < _
  rw [(TourSwitchTranslationHybrid.chart_no hint w hit).2]
  have arithmetic : 2700*(rawBudget (65^4) (65^2)+3) < TourSwitchBranch.failureFloor (65^2) 65 := by decide
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2700 (Nat.add_le_add_right (matched_work 31 false) 3))
    (lt_of_lt_of_le arithmetic (reflection_work 31 hint))

end PhysicalPnp.TourSwitchTranslation
