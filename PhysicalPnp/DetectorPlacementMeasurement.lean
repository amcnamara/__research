import PhysicalPnp.DetectorPlacementMeasurementState

/-! Exact one-copy readout for any installed sensor set. An arbitrary
collective two-outcome effect has an accepting response on each local basis
state. Projecting onto the complement of the all-dark basis vector attains
the maximum increase over reference acceptance. -/

namespace PhysicalPnp.DetectorPlacementMeasurement

open Matrix
open scoped BigOperators Matrix ComplexOrder
open QuantumSearchMixedAdvice (Density)
open FixedSearchFingerprint (Effect mixedProbability)
open TourSwitchLaneQuantum (basisState detector basis_read)
open private entry from PhysicalPnp.TourSwitchLaneQuantum

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def response (E : Effect J) (j : J) : ℝ := (E.op j j).re

private theorem diagonal_nonnegative (A : Matrix J J ℂ) (pos : A.PosSemidef) (j : J) :
    0 ≤ (A j j).re := by
  simpa only [mulVec_single_one,←Pi.single_star,star_one,single_dotProduct,one_mul,transpose_apply]
    using pos.re_dotProduct_nonneg (Pi.single j 1)

theorem response_bounds (E : Effect J) (j : J) : 0 ≤ response E j ∧ response E j ≤ 1 := by
  refine ⟨diagonal_nonnegative E.op E.positive j,?_⟩
  have bound := diagonal_nonnegative _ E.complement j
  simpa [response] using bound

theorem basis_response (E : Effect J) (j : J) :
    mixedProbability E (basisState j) = response E j := by
  simp [mixedProbability,basisState,Matrix.trace,Matrix.diag,Matrix.diagonal_mul,response]

private theorem histogram_read (E : Effect J) (xs : List J) :
    ((histogram xs * E.op).trace).re = (xs.map (response E)).sum := by
  induction xs with
  | nil => simp [histogram]
  | cons x xs ih =>
    change ((((basisState x).op + histogram xs) * E.op).trace).re = _
    rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re,ih]
    change mixedProbability E (basisState x) + _ = _
    rw [basis_response]
    rfl

theorem mixture_read (E : Effect J) (xs : List J) :
    ((mixture xs * E.op).trace).re = (xs.map (response E)).sum / (xs.length : ℝ) := by
  rw [mixture,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul,histogram_read,
    div_eq_inv_mul]

def excited (ps : List (Finset I)) (S : Finset I) (E : Effect (Observation S)) : ℝ :=
  ((reduced ps S * E.op).trace).re

def reference (S : Finset I) (E : Effect (Observation S)) : ℝ :=
  mixedProbability E (basisState (dark S))

def gap (ps : List (Finset I)) (S : Finset I) (E : Effect (Observation S)) : ℝ :=
  excited ps S E - reference S E

theorem excited_read (ps : List (Finset I)) (S : Finset I) (E : Effect (Observation S)) :
    excited ps S E = (ps.map (fun p => response E (observe S p))).sum / (ps.length : ℝ) := by
  simp [excited,reduced_eq,mixture_read,List.map_map,Function.comp_def]

theorem excited_born (ps : List (Finset I)) (S : Finset I) (h : ps≠[])
    (E : Effect (Observation S)) : excited ps S E = mixedProbability E (installedState ps S h) := rfl

omit [Fintype I] in
private theorem centered (ps : List (Finset I)) (S : Finset I) (E : Effect (Observation S)) :
    (ps.map (fun p => response E (observe S p)-response E (dark S))).sum =
      (ps.map (fun p => response E (observe S p))).sum - (ps.length : ℝ)*response E (dark S) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

theorem gap_read (ps : List (Finset I)) (S : Finset I) (h : ps≠[]) (E : Effect (Observation S)) :
    gap ps S E = (ps.map (fun p => response E (observe S p)-response E (dark S))).sum / ps.length := by
  have hn : (ps.length : ℝ) ≠ 0 := by exact_mod_cast fun h' => h (List.length_eq_zero_iff.mp h')
  rw [gap,excited_read,reference,basis_response,centered]
  field_simp

omit [Fintype I] in
private theorem centered_le (ps : List (Finset I)) (S : Finset I) (E : Effect (Observation S)) :
    (ps.map (fun p => response E (observe S p)-response E (dark S))).sum ≤
      (ps.length : ℝ) - (missed ps S : ℝ) := by
  induction ps with
  | nil => simp [missed]
  | cons p ps ih =>
    by_cases apart : Disjoint p S
    · have dark' := (observed_dark S p).mpr apart
      simpa [missed,apart,dark'] using ih
    · have off := (response_bounds E (dark S)).1
      have on_ := (response_bounds E (observe S p)).2
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have misses : missed (p::ps) S=missed ps S := by simp [missed,apart]
      rw [misses]
      linarith

theorem gap_le (ps : List (Finset I)) (S : Finset I) (h : ps≠[]) (E : Effect (Observation S)) :
    gap ps S E ≤ 1 - (missed ps S : ℝ)/ps.length := by
  have hn : (0:ℝ) < ps.length := by
    exact_mod_cast List.length_pos_iff.mpr h
  rw [gap_read ps S h E]
  have bound := div_le_div_of_nonneg_right (centered_le ps S E) hn.le
  rwa [sub_div,div_self hn.ne'] at bound

/-- The accepting projector records any lit sensor. -/
def anyLit (S : Finset I) : Effect (Observation S) :=
  detector (fun u => decide (u ≠ dark S))

omit [Fintype I] in
theorem anyLit_projector (S : Finset I) : (anyLit S).op * (anyLit S).op = (anyLit S).op := by
  classical
  change Matrix.diagonal _ * Matrix.diagonal _ = _
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext u
  by_cases awake : u = dark S <;> simp [awake,entry]

omit [Fintype I] in
private theorem anyLit_response (S : Finset I) (u : Observation S) :
    response (anyLit S) u = if u=dark S then 0 else 1 := by
  rw [←basis_response,anyLit,basis_read]
  split <;> simp_all

omit [Fintype I] in
theorem anyLit_reference (S : Finset I) : reference S (anyLit S) = 0 := by
  simp [reference,basis_response,anyLit_response]

omit [Fintype I] in
private theorem observed_count (ps : List (Finset I)) (S : Finset I) :
    (ps.map (fun p => response (anyLit S) (observe S p))).sum =
    (ps.length : ℝ) - (missed ps S : ℝ) := by
  induction ps with
  | nil => simp [missed]
  | cons p ps ih =>
    by_cases apart : Disjoint p S <;>
      simp [missed,anyLit_response,observed_dark,apart] at ih ⊢ <;> linarith

theorem optimal_gap (ps : List (Finset I)) (S : Finset I) (h : ps≠[]) :
    gap ps S (anyLit S) = 1-(missed ps S : ℝ)/ps.length := by
  have hn : (ps.length : ℝ) ≠ 0 := by exact_mod_cast fun h' => h (List.length_eq_zero_iff.mp h')
  rw [gap,anyLit_reference,sub_zero,excited_read,observed_count,sub_div,div_self hn]

theorem maximum_gap (ps : List (Finset I)) (S : Finset I) (h : ps≠[]) :
    IsGreatest (Set.range (gap ps S)) (1-(missed ps S : ℝ)/ps.length) :=
  ⟨⟨anyLit S,optimal_gap ps S h⟩,fun _ ⟨E,eq⟩ => eq ▸ gap_le ps S h E⟩

theorem perfect_iff (ps : List (Finset I)) (S : Finset I) (h : ps≠[]) :
    (∃ E, gap ps S E = 1) ↔ missed ps S = 0 := by
  constructor
  · rintro ⟨E,one⟩
    have hn : (0:ℝ) < ps.length := by exact_mod_cast List.length_pos_iff.mpr h
    have bound := gap_le ps S h E
    rw [one] at bound
    have zero : (missed ps S : ℝ) / ps.length ≤ 0 := by linarith
    have nonpos := (div_le_iff₀ hn).mp zero
    simpa using nonpos
  · intro zero
    exact ⟨anyLit S,by simp [optimal_gap ps S h,zero]⟩

theorem perfect_born_iff (ps : List (Finset I)) (S : Finset I) (h : ps≠[]) :
    (∃ E, reference S E=0 ∧ excited ps S E=1) ↔ ∀ p ∈ ps, (p∩S).Nonempty := by
  rw [←missed_zero_iff,←perfect_iff ps S h]
  constructor
  · rintro ⟨E,zero,one⟩
    exact ⟨E,by simp [gap,zero,one]⟩
  · intro perfect
    have miss := (perfect_iff ps S h).mp perfect
    refine ⟨anyLit S,anyLit_reference S,?_⟩
    simpa [gap,anyLit_reference,miss] using optimal_gap ps S h

private theorem other_response (E : Effect J) (j : J) :
    response (TourSwitchLaneQuantum.other E) j = 1-response E j := by
  simp [response,TourSwitchLaneQuantum.other]

omit [Fintype I] in
private theorem other_sum (ps : List (Finset I)) (S : Finset I) (E : Effect (Observation S)) :
    (ps.map (fun p => response (TourSwitchLaneQuantum.other E) (observe S p) -
      response (TourSwitchLaneQuantum.other E) (dark S))).sum =
    -(ps.map (fun p => response E (observe S p) - response E (dark S))).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,other_response,other_response]
    ring

theorem abs_gap_le (ps : List (Finset I)) (S : Finset I) (h : ps≠[]) (E : Effect (Observation S)) :
    |gap ps S E| ≤ 1-(missed ps S : ℝ)/ps.length := by
  have other := gap_le ps S h (TourSwitchLaneQuantum.other E)
  rw [gap_read ps S h (TourSwitchLaneQuantum.other E),other_sum,neg_div,←gap_read ps S h E] at other
  exact abs_le.mpr ⟨by linarith, gap_le ps S h E⟩

theorem no_sensors (ps : List (Finset I)) (h : ps≠[]) (E : Effect (Observation (∅ : Finset I))) :
    gap ps ∅ E = 0 := by
  have bound := abs_gap_le ps ∅ h E
  have hn : (ps.length : ℝ) ≠ 0 := by exact_mod_cast fun h' => h (List.length_eq_zero_iff.mp h')
  have allMissed : missed ps (∅ : Finset I)=ps.length := by simp [missed]
  rw [allMissed,div_self hn,sub_self] at bound
  exact abs_nonpos_iff.mp bound

omit [Fintype I] in
theorem basis_size (S : Finset I) : Fintype.card (Observation S)=2^S.card := by
  simp [Observation,Fintype.card_fun]

theorem threshold_iff (ps : List (Finset I)) (S : Finset I) (h : ps≠[]) (t : ℝ) :
    (∃ E, t ≤ gap ps S E) ↔ t ≤ 1-(missed ps S : ℝ)/ps.length := by
  constructor
  · rintro ⟨E,bound⟩; exact bound.trans (gap_le ps S h E)
  · intro bound; exact ⟨anyLit S,(optimal_gap ps S h) ▸ bound⟩

end
end PhysicalPnp.DetectorPlacementMeasurement
