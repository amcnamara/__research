import PhysicalPnp.FixedSearchFingerprintComparison

/-! Successive binary projective measurements of one complex state.
The first instrument puts its two unnormalized output vectors in orthogonal
detector records. A second measurement uses the same projector in both records. -/
namespace PhysicalPnp.FixedSearchFingerprint.Disturbance

open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The orthogonal projector with codomain the original Hilbert space. -/
def project (S : Submodule ℂ H) [S.HasOrthogonalProjection] : H →L[ℂ] H :=
  S.subtypeL.comp S.orthogonalProjection

/-- The two detector outcomes occupy distinct components of a Hilbert direct sum. -/
abbrev Record (H : Type*) [NormedAddCommGroup H] := PiLp 2 (fun _ : Bool => H)

private def split (S : Submodule ℂ H) [S.HasOrthogonalProjection] (v : H) : Record H :=
  (WithLp.equiv 2 _).symm (fun bit => if bit then project S v else project Sᗮ v)

/-- The ideal binary projective instrument records its outcome without losing total mass. -/
def instrument (S : Submodule ℂ H) [S.HasOrthogonalProjection] : H →ₗᵢ[ℂ] Record H where
  toFun := split S
  map_add' v w := by ext bit; cases bit <;> simp [split]
  map_smul' c v := by ext bit; cases bit <;> simp [split]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection v S).symm

/-- Use the second projector on the measured system in each possible detector record. -/
def filterRecord (T : Submodule ℂ H) [T.HasOrthogonalProjection] : Record H →ₗ[ℂ] Record H where
  toFun z := (WithLp.equiv 2 _).symm (fun bit => project T (z bit))
  map_add' z w := by ext bit; simp
  map_smul' c z := by ext bit; simp

/-- The joint yes event allows either detector record and requires the system to lie in `T`. -/
def recordSpace (T : Submodule ℂ H) : Submodule ℂ (Record H) where
  carrier := {z | ∀ bit, z bit ∈ T}
  zero_mem' _ := T.zero_mem
  add_mem' h k bit := T.add_mem (h bit) (k bit)
  smul_mem' c _ h bit := T.smul_mem c (h bit)

private theorem record_orthogonal (T : Submodule ℂ H) [T.HasOrthogonalProjection]
    (z : Record H) : z - filterRecord T z ∈ (recordSpace T)ᗮ := by
  apply ((recordSpace T).mem_orthogonal' _).mpr
  intro w hw
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero (fun bit _ => T.orthogonalProjection_inner_eq_zero (z bit) _ (hw bit))

instance (T : Submodule ℂ H) [T.HasOrthogonalProjection] : (recordSpace T).HasOrthogonalProjection where
  exists_orthogonal z := ⟨filterRecord T z, fun bit => (T.orthogonalProjection (z bit)).2,
    record_orthogonal T z⟩

theorem record_project (T : Submodule ℂ H) [T.HasOrthogonalProjection] (z : Record H) :
    project (recordSpace T) z = filterRecord T z :=
  Submodule.eq_orthogonalProjection_of_mem_orthogonal (fun bit => (T.orthogonalProjection (z bit)).2)
    (record_orthogonal T z)

/-- Retain both first outcomes and ask only whether the second test succeeds. -/
def acceptAfter (S T : Submodule ℂ H) [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (v : H) : ℝ := ‖filterRecord T (instrument S v)‖ ^ 2

theorem record_born (S T : Submodule ℂ H) [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (v : H) : acceptAfter S T v = QuantumReadout.yesProbability (recordSpace T) (instrument S v) := by
  change _ = ‖project (recordSpace T) (instrument S v)‖ ^ 2
  rw [record_project]
  rfl

theorem branch_sum (S T : Submodule ℂ H) [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (v : H) : acceptAfter S T v =
      QuantumReadout.yesProbability T (project S v) +
      QuantumReadout.yesProbability T (project Sᗮ v) := by
  rw [acceptAfter, PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]
  rfl

/-- The projector testing whether the initial pure state is recovered. -/
abbrev own (v : H) := Submodule.span ℂ ({v} : Set H)

theorem own_fixed (v : H) : project (own v) v = v := by
  exact congrArg Subtype.val ((own v).orthogonalProjection_mem_subspace_eq_self
    ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩)

theorem own_certain (v : H) (unit : ‖v‖ = 1) : QuantumReadout.yesProbability (own v) v = 1 := by
  change ‖project (own v) v‖ ^ 2 = 1
  rw [own_fixed, unit, one_pow]

private theorem branch_return (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (v : H) (unit : ‖v‖ = 1) :
    QuantumReadout.yesProbability (own v) (project S v) = (QuantumReadout.yesProbability S v) ^ 2 := by
  rw [QuantumReadout.yesProbability, ← Submodule.norm_coe,
    Submodule.orthogonalProjection_unit_singleton ℂ unit, norm_smul, unit, mul_one]
  change ‖⟪v, (S.orthogonalProjection v : H)⟫_ℂ‖ ^ 2 = (‖S.orthogonalProjection v‖ ^ 2) ^ 2
  rw [← S.inner_orthogonalProjection_eq_of_mem_right (S.orthogonalProjection v) v,
    inner_self_eq_norm_sq_to_K, norm_pow]
  simp

/-- The probability of recovering the original state after an unselected projective read. -/
theorem retention (S : Submodule ℂ H) [S.HasOrthogonalProjection] (v : H) (unit : ‖v‖ = 1) :
    let p := QuantumReadout.yesProbability S v
    acceptAfter S (own v) v = p ^ 2 + (1 - p) ^ 2 := by
  dsimp only
  rw [branch_sum, branch_return S v unit, branch_return Sᗮ v unit]
  have h := Submodule.norm_sq_eq_add_norm_sq_projection v S
  rw [unit, one_pow] at h
  have complement : QuantumReadout.yesProbability Sᗮ v = 1 - QuantumReadout.yesProbability S v := by
    unfold QuantumReadout.yesProbability
    linarith
  rw [complement]

/-- On a normalized state the variance of a binary zero/one read is `p*(1-p)`. -/
def variance (S : Submodule ℂ H) [S.HasOrthogonalProjection] (v : H) : ℝ :=
  let p := QuantumReadout.yesProbability S v
  p * (1 - p)

theorem own_variance (v : H) (unit : ‖v‖ = 1) : variance (own v) v = 0 := by
  simp [variance, own_certain v unit]

theorem loss_eq_twice_variance (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (v : H) (unit : ‖v‖ = 1) : 1 - acceptAfter S (own v) v = 2 * variance S v := by
  dsimp [variance]
  rw [retention S v unit]
  ring

/-- A strictly intermediate first probability witnesses failure of the two projectors to commute. -/
theorem noncommute (S : Submodule ℂ H) [S.HasOrthogonalProjection] (v : H) (unit : ‖v‖ = 1)
    (pos : 0 < QuantumReadout.yesProbability S v) (lt : QuantumReadout.yesProbability S v < 1) :
    ¬ Function.Commute (project (own v)) (project S) := by
  intro commute
  have same := commute v
  rw [own_fixed] at same
  have h := branch_return S v unit
  change ‖project (own v) (project S v)‖ ^ 2 = _ at h
  rw [same] at h
  change QuantumReadout.yesProbability S v = (QuantumReadout.yesProbability S v) ^ 2 at h
  nlinarith [mul_pos pos (sub_pos.mpr lt)]

open FixedSearch.Crossing.Files (Payload)

/-- Born probability for the original name after the same message has been tested against `b`. -/
def reread (q : ℕ) [NeZero q] (a b : Payload n) : ℝ :=
  acceptAfter (receiver (evaluations q b)) (receiver (evaluations q a)) (state (evaluations q a))

theorem name_probability (q : ℕ) [NeZero q] (a b : Payload n) :
    equalityProbability (evaluations q a) (evaluations q b) =
      ‖⟪state (evaluations q b), state (evaluations q a)⟫_ℂ‖ ^ 2 := by
  let v := state (evaluations q b)
  have unit : ‖v‖ = 1 := normalized _
  change QuantumReadout.yesProbability (own v) _ = ‖⟪v, _⟫_ℂ‖ ^ 2
  rw [QuantumReadout.yesProbability, ← Submodule.norm_coe,
    Submodule.orthogonalProjection_unit_singleton ℂ unit, norm_smul, unit, mul_one]

theorem name_retention (q : ℕ) [NeZero q] (a b : Payload n) :
    let p := equalityProbability (evaluations q a) (evaluations q b)
    reread q a b = p ^ 2 + (1 - p) ^ 2 :=
  retention _ _ (normalized _)

/-- Each name preparation supplies a unit eigenstate of its own yes projector. -/
theorem name_eigenstate (q : ℕ) [NeZero q] (a : Payload n) :
    let f := evaluations q a
    project (receiver f) (state f) = state f ∧ equalityProbability f f = 1 ∧
      variance (receiver f) (state f) = 0 :=
  ⟨own_fixed _, own_certain _ (normalized _), own_variance _ (normalized _)⟩

theorem name_noncommute (q : ℕ) [NeZero q] (a b : Payload n)
    (pos : 0 < equalityProbability (evaluations q a) (evaluations q b))
    (lt : equalityProbability (evaluations q a) (evaluations q b) < 1) :
    ¬ Function.Commute (project (receiver (evaluations q a))) (project (receiver (evaluations q b))) :=
  noncommute _ _ (normalized _) pos lt

/-- For the names representing 1 and z over the five-element field, both detector
records are kept. The initially certain test loses exactly 48/625 on the same system. -/
theorem two_bit_disturbance :
    let a : Payload 2 := fun i => i.val == 0
    let b : Payload 2 := fun i => i.val == 1
    let f := evaluations 5 a
    let g := evaluations 5 b
    equalityProbability f f = 1 ∧ equalityProbability f g = 1/25 ∧
      reread 5 a b = 577/625 ∧ 1 - reread 5 a b = 48/625 ∧
      ¬ Function.Commute (project (receiver f)) (project (receiver g)) := by
  let a : Payload 2 := fun i => i.val == 0
  let b : Payload 2 := fun i => i.val == 1
  let f := evaluations 5 a
  let g := evaluations 5 b
  have sat : 1 - equalityProbability f g = 24/25 := two_bit.1
  have cross : equalityProbability f g = 1/25 := by linarith
  have after : reread 5 a b = 577/625 := by
    rw [name_retention]
    change (equalityProbability f g) ^ 2 + (1 - equalityProbability f g) ^ 2 = _
    rw [cross]
    norm_num
  exact ⟨(name_eigenstate 5 a).2.1, cross, after, by rw [after]; norm_num,
    name_noncommute 5 a b (by change 0 < equalityProbability f g; rw [cross]; norm_num)
      (by change equalityProbability f g < 1; rw [cross]; norm_num)⟩

end
end PhysicalPnp.FixedSearchFingerprint.Disturbance
