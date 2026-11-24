import PhysicalPnp.FixedSearchFingerprintWork
import PhysicalPnp.FixedSearchFingerprintExact

/-! The sent object fits in an actual binary quantum register by a linear
isometric embedding. A classical private-coin sender can also send the two
field elements directly, with a linear collision probability. -/
namespace PhysicalPnp.FixedSearchFingerprint

open scoped InnerProductSpace
open FixedSearch.Crossing.Files (Payload file)
open QuantumSearchMixedAdvice (Density)

noncomputable section

private abbrev Padded (q : ℕ) := Index q ⊕ Fin (2^qubits q-q^2)

private def pad {q : ℕ} [NeZero q] (v : Space q) : EuclideanSpace ℂ (Padded q) :=
  (WithLp.equiv 2 _).symm (Sum.elim (fun i=>v i) (fun _=>0))

private def padding (q : ℕ) [NeZero q] : Space q →ₗᵢ[ℂ] EuclideanSpace ℂ (Padded q) where
  toFun := pad
  map_add' v w := by ext j; cases j <;> simp [pad]
  map_smul' c v := by ext j; cases j <;> simp [pad]
  norm_map' v := by
    have sq : ‖pad v‖^2=‖v‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
      simp [pad]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq

private def numbers (q : ℕ) [NeZero q] : Padded q ≃ Fin (2^qubits q) :=
  (Fintype.equivFin _).trans (finCongr (by
    change Fintype.card (Index q ⊕ Fin (2^qubits q-q^2))=_
    simp only [Fintype.card_sum,Fintype.card_fin,Index,Fintype.card_prod,ZMod.card,←pow_two]
    have := fits q
    omega))

/-- Embed into the complex amplitudes of exactly `qubits q` physical binary coordinates. -/
def channel (q : ℕ) [NeZero q] : Space q →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2^qubits q)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (numbers q)).toLinearIsometry.comp (padding q)

private theorem project_prob {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u v : H) (unit : ‖u‖=1) :
    QuantumReadout.yesProbability (Submodule.span ℂ ({u}:Set H)) v=‖⟪u,v⟫_ℂ‖^2 := by
  rw [QuantumReadout.yesProbability,←Submodule.norm_coe,
    Submodule.orthogonalProjection_unit_singleton ℂ unit,norm_smul,unit,mul_one]

theorem channel_readout (q : ℕ) [NeZero q] (a b : Payload n) :
    let v := channel q (state (evaluations q a))
    let u := channel q (state (evaluations q b))
    QuantumReadout.yesProbability (Submodule.span ℂ ({u}:Set _)) v=(collisionRate q a b)^2 := by
  dsimp only
  rw [project_prob _ _ (by simp),LinearIsometry.inner_map_map]
  exact (project_prob _ _ (normalized _)).symm.trans (born (evaluations q a) (evaluations q b))

/-- A receiver can undo its own publicly specified controlled additions and
then use a fixed reference projection. -/
theorem inverse_readout {q : ℕ} [NeZero q] (f g : ZMod q→ZMod q) :
    QuantumReadout.yesProbability (receiver (fun _ : ZMod q=>0)) ((prepare g).symm (state f))=equalityProbability f g := by
  have pull := (prepare g).inner_map_map (state (fun _=>0)) ((prepare g).symm (state f))
  rw [prepared,LinearIsometryEquiv.apply_symm_apply] at pull
  exact (project_prob _ _ (normalized _)).trans ((congrArg (fun z : ℂ=>‖z‖^2) pull.symm).trans
    (project_prob _ _ (normalized _)).symm)

/-- The SAT outcome is also the Born probability of the complementary projector. -/
theorem sat_effect {q : ℕ} [NeZero q] (a b : Payload n) : satProbability q a b=
    QuantumReadout.yesProbability (receiver (evaluations q b))ᗮ (state (evaluations q a)) := by
  let S := receiver (evaluations q b)
  let v := state (evaluations q a)
  have h := Submodule.norm_sq_eq_add_norm_sq_projection v S
  have one : ‖v‖=1 := normalized _
  rw [one] at h
  change 1-‖S.orthogonalProjection v‖^2=‖Sᗮ.orthogonalProjection v‖^2
  linarith

theorem error_bound (q : ℕ) [Fact q.Prime] (a b : Payload n) (ne : a≠b) :
    1-satProbability q a b≤(((n-1:ℕ):ℝ)/(q:ℝ))^2 := by
  rw [sat_probability,sub_sub_cancel]
  exact pow_le_pow_left₀ (by unfold collisionRate; positivity) (collision_le q a b ne) 2

/-- Exact conflict detection on the raw files requires at least n qubits
for any one-way mixed message and any receiver-dependent binary effects. -/
theorem exact_raw_qubits {n s : ℕ} (send : Payload n→Density (Fin (2^s))) (meter : Payload n→Effect (Fin (2^s)))
    (correct : ∀a b,mixedProbability (meter b) (send a)=if HistoryCNF.binarySATLanguage (file a b) then 0 else 1) : n≤s := by
  have lower := exact_names send meter (fun i j=>by
    rw [correct,FixedSearch.Crossing.Files.sat]
    by_cases h : i=j
    · subst j; simp
    · simp [h,Ne.symm h])
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by simpa using lower)

/-- A uniform field point selected by the sender suffices for a classical
one-way test. Its value is included in the transmitted pair. -/
theorem classical_quarter (q : ℕ) [Fact q.Prime] (large : 4*n<q) (a b : Payload n) (different : a≠b) :
    collisionRate q a b≤1/4 := by
  have h : 4*(n-1)≤q := by omega
  have cast : 4*((n-1:ℕ):ℝ)≤q := by exact_mod_cast h
  have positive : 0<(q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  apply (collision_le q a b different).trans
  apply (div_le_iff₀ positive).mpr
  linarith

theorem hundred_classical (a b : Payload 100) (ne : a≠b) : qubits 401=18 ∧ collisionRate 401 a b≤1/4 := by
  letI : Fact (Nat.Prime 401) := ⟨by norm_num⟩
  have hi : Nat.clog 2 401≤9 := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (by decide)
  have lo : ¬Nat.clog 2 401≤8 := fun h=>(by decide : ¬401≤2^8) ((Nat.le_pow_iff_clog_le (by decide : 1<2)).mpr h)
  exact ⟨by unfold qubits; omega,classical_quarter 401 (n:=100) (by decide) a b ne⟩

/-- Here the two different coefficient words represent 1 and z over the five-element field. -/
theorem two_bit : let a : Payload 2 := fun i=>i.val==0
    let b : Payload 2 := fun i=>i.val==1
    satProbability 5 a b=24/25 ∧ collisionRate 5 a b=1/5 := by
  let a : Payload 2 := fun i=>i.val==0
  let b : Payload 2 := fun i=>i.val==1
  change satProbability 5 a b=_ ∧ collisionRate 5 a b=_
  have c : (PinHashSearch.collisions (p:=5) a b).card=1 := by decide
  norm_num [sat_probability,collisionRate,c]

end
end PhysicalPnp.FixedSearchFingerprint
