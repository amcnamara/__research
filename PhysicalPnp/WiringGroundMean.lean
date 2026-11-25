import PhysicalPnp.WiringGroundMeanFamily

/-! Per-station squared-amplitude readout at the exact closed error threshold.
The two opposite raw verdicts share a station count, a file length and an
admissible measured value. -/
namespace PhysicalPnp.WiringGroundMean
open SharingCircle (rot)
open WiringIntegerGround (ground ground_gap minimal)
open WiringNinePhase (Affine)

noncomputable def minimum (j : ℕ) (live : Bool) : ℕ :=
  ground (rot (stations j)) (copy j live) (witness_rows j live)

theorem minimum_exact (j : ℕ) (live : Bool) :
    minimum j live=(if live then 4 else 6)+j := by
  cases live with
  | true =>
    change minimum j true=4+j
    have h := (ground_gap _ _ (witness_rows j true)).1 ((file_iff j true).mpr rfl)
    change 3*(minimum j true:ℤ)=(stations j:ℤ) at h
    simp only [stations,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    omega
  | false =>
    change minimum j false=6+j
    have no : ¬HistoryCNF.BinarySAT (file j false) := fun h=>Bool.noConfusion ((file_iff j false).mp h)
    have low := (ground_gap _ _ (witness_rows j false)).2 no
    have high := minimal _ _ (witness_rows j false) _ (witness_rows j false)
    change (stations j : ℤ)+6≤3*(minimum j false:ℤ) at low
    change (minimum j false:ℤ)≤WiringIntegerGround.energy (witness j false) at high
    rw [witness_energy] at high
    change (minimum j false : ℤ)≤6+j at high
    simp only [stations,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at low
    omega

theorem exact_gap (j : ℕ) :
    minimum j true=stations j / 3 ∧ minimum j false=stations j / 3+2 := by
  simp only [minimum_exact,stations,ite_true,Bool.false_eq_true,ite_false]
  omega

noncomputable def mean (j : ℕ) (live : Bool) : ℝ := (minimum j live:ℝ)/(stations j:ℝ)

private theorem pos (j : ℕ) : (0:ℝ)<stations j := Nat.cast_pos.mpr (by unfold stations; omega)

theorem mean_eq (j : ℕ) (live : Bool) :
    mean j live=1/3+(if live then 0 else 2/(stations j:ℝ)) := by
  have hn := (pos j).ne'
  cases live <;> simp only [mean,minimum_exact,Bool.false_eq_true,ite_false,ite_true,
    Nat.cast_add,Nat.cast_ofNat,add_zero]
  all_goals field_simp [hn]
  all_goals push_cast [stations]
  all_goals ring

noncomputable def midpoint (j : ℕ) : ℝ := 1/3+1/(stations j:ℝ)

/-- The same midpoint lies exactly on both closed error boundaries. -/
theorem midpoint_error (j : ℕ) (live : Bool) :
    |midpoint j-mean j live|=1/(stations j:ℝ) := by
  rw [midpoint,mean_eq]
  have gap : (0:ℝ) ≤ 1/(stations j:ℝ) := by positivity
  cases live
  · simp only [Bool.false_eq_true,ite_false]
    rw [show (1:ℝ)/3+1/(stations j:ℝ)-(1/3+2/(stations j:ℝ)) = -(1/(stations j:ℝ)) by ring,
      abs_neg,abs_of_nonneg gap]
  · simp [abs_of_nonneg gap]

/-- A strict error below the radius decides the verdict for any positive
station count and any feasible integer instance using the earlier total-energy sensor. -/
theorem strict_sensor {n : ℕ} (hn : 0<n) (e p : SharingCircle.Order n)
    {x : Fin n→ℤ} (ok : Affine ℤ e p x) (read : ℝ)
    (error : |read-(ground e p ok:ℝ)/(n:ℝ)|<1/(n:ℝ)) :
    read<1/3+1/(n:ℝ) ↔ HistoryCNF.BinarySAT (SharingCircle.word e p) := by
  have positive : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have shift : read*(n:ℝ)-(ground e p ok:ℝ)=(read-(ground e p ok:ℝ)/(n:ℝ))*(n:ℝ) := by
    field_simp
  have total : |read*(n:ℝ)-(ground e p ok:ℝ)|<1 := by
    rw [shift,abs_mul,abs_of_pos positive]
    exact (lt_div_iff₀ positive).mp error
  rw [←WiringIntegerGround.sensor e p ok (read*(n:ℝ)) total]
  have threshold : ((n:ℝ)/3+1)/(n:ℝ)=1/3+1/(n:ℝ) := by field_simp
  rw [←threshold,lt_div_iff₀ positive]

/-- Even a decision rule selected by station count and exact raw word length
fails on one member at their common admissible midpoint reading. -/
theorem closed_ambiguity (j : ℕ) (classify : ℕ→ℕ→ℝ→Bool) :
    ∃ live, |midpoint j-mean j live|≤1/(stations j:ℝ) ∧
      ¬(classify (stations j) (file j live).length (midpoint j)=true ↔
        HistoryCNF.BinarySAT (file j live)) := by
  cases h:classify (stations j) (file j true).length (midpoint j)
  · refine ⟨true,(midpoint_error j true).le,?_⟩
    simp [h,file_iff]
  · refine ⟨false,(midpoint_error j false).le,?_⟩
    rw [←same_length j]
    simp [h,file_iff]

theorem arbitrarily_large (lower : ℕ) (classify : ℕ→ℕ→ℝ→Bool) :
    ∃ j, lower≤stations j ∧ (file j true).length=(file j false).length ∧
      ∃live, |midpoint j-mean j live|≤1/(stations j:ℝ) ∧
        ¬(classify (stations j) (file j live).length (midpoint j)=true ↔
          HistoryCNF.BinarySAT (file j live)) :=
  ⟨lower,by unfold stations;omega,same_length lower,closed_ambiguity lower classify⟩

end PhysicalPnp.WiringGroundMean
