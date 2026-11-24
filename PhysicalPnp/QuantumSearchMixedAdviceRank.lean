import PhysicalPnp.QuantumSearchMixedAdviceDensity

/-! Each occupied spectral mode of perfectly recovering advice consumes
part of the one-query capacity. The common input isometry acts on the
density operator in the retained register; no purifying system or
ensemble label is supplied to it. -/
namespace PhysicalPnp.QuantumSearchMixedAdvice

open QuantumSearchRegister (Memory Device mode mode_norm reader finalState)
open QuantumSearchHybrid (State)
open scoped InnerProductSpace ComplexOrder
open private coordinate_le from PhysicalPnp.QuantumSearchMixedAdvice
open private overlap_flip from PhysicalPnp.QuantumSearchRegisterExact
open private concentrated from PhysicalPnp.QuantumSearchOne

noncomputable section
variable {A X J K : Type*} [Fintype A] [Fintype X] [Fintype J] [DecidableEq A] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

omit [DecidableEq A] in
theorem component_perfect (d : Device A X K) (s : Ensemble A J) (t : ℕ) (i : X)
    (perfect : success d s t i = 1) (j : J) (live : 0 < s.weight j) :
    ‖finalState d t i (s.ket j) i‖^2 = 1 := by
  let p := fun k => ‖finalState d t i (s.ket k) i‖^2
  have le (k : J) : s.weight k * p k ≤ s.weight k := by
    simpa using mul_le_mul_of_nonneg_left (coordinate_le d _ (s.unit k) t i) (s.nonneg k)
  have mean : (∑ k, s.weight k * p k) = ∑ k, s.weight k := perfect.trans s.mass.symm
  have eq := (Finset.sum_eq_sum_iff_of_le (fun k _ => le k)).mp mean j (Finset.mem_univ j)
  exact (mul_left_cancel₀ live.ne' (eq.trans (mul_one _).symm) : p j = 1)

private theorem outer_basis (b : OrthonormalBasis A ℂ (Memory A)) : (∑ j, outer (b j)) = 1 := by
  ext a c
  have h := b.sum_inner_mul_inner (mode a) (mode c)
  simpa [Matrix.sum_apply, outer, mode, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, EuclideanSpace.single_apply, Matrix.one_apply] using h

/-- Summed output mass is invariant under a change of orthonormal input basis. -/
theorem basis_weight (L : Memory A →ₗ[ℂ] K) (b : OrthonormalBasis A ℂ (Memory A)) :
    (∑ j, ‖L (b j)‖^2) = ∑ a, ‖L (mode a)‖^2 := by
  let E := gram L
  have h := congrArg (fun M : Matrix A A ℂ => (M * E).trace) (outer_basis b)
  change ((∑ j, outer (b j)) * gram L).trace = (1 * gram L).trace at h
  rw [Finset.sum_mul, Matrix.trace_sum, one_mul] at h
  simp only [trace_outer] at h
  have re := congrArg Complex.re h
  simpa [Matrix.trace, gram, Complex.re_sum, inner_self_eq_norm_sq_to_K, ←Complex.ofReal_pow] using re

private abbrev Active (ρ : Density A) := {a : A // ρ.positive.1.eigenvalues a ≠ 0}
private abbrev Modes (ρ : X → Density A) := (i : X) × Active (ρ i)
private def state (ρ : X → Density A) (s : Modes ρ) : Memory A := (spectral (ρ s.1)).ket s.2.1
private def shifted (d : Device A X K) (ρ : X → Density A) (s : Modes ρ) : State X K :=
  QuantumSearchHybrid.flip s.1 (d.load (state ρ s))

private theorem active_weight (L : Memory A →ₗ[ℂ] K) (ρ : Density A) :
    (∑ j : Active ρ, ‖L ((spectral ρ).ket j.1)‖^2) ≤ ∑ a, ‖L (mode a)‖^2 := by
  classical
  let p := fun j : A => ρ.positive.1.eigenvalues j ≠ 0
  let f := fun j : A => ‖L ((spectral ρ).ket j)‖^2
  calc
    _ = ∑ a ∈ Finset.univ.filter p, f a :=
      (Finset.sum_subtype _ (fun x => by simp [p]) f).symm
    _ ≤ ∑ a, f a := Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)
    _ = _ := basis_weight L ρ.positive.1.eigenvectorBasis

private theorem input_mass (d : Device A X K) (ρ : X → Density A) :
    (∑ s : Modes ρ, ‖d.load (state ρ s) s.1‖^2) ≤ (Fintype.card A : ℝ) := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i : X, ∑ a : A, ‖d.load (mode a) i‖^2 :=
      Finset.sum_le_sum (fun i _ => active_weight (readMap d 0 i) (ρ i))
    _ = ∑ a : A, ∑ i : X, ‖d.load (mode a) i‖^2 := Finset.sum_comm
    _ = ∑ _ : A, (1 : ℝ) := Finset.sum_congr rfl (fun a _ => by
      rw [← PiLp.norm_sq_eq_of_L2, d.load.norm_map, mode_norm]; norm_num)
    _ = _ := by simp

omit [DecidableEq A] in
private theorem flip_inner (i : X) (u v : State X K) :
    ⟪QuantumSearchHybrid.flip i u,QuantumSearchHybrid.flip i v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : j=i
  · subst j; simp [QuantumSearchHybrid.flip, QuantumSearchHybrid.pack]
  · simp [QuantumSearchHybrid.flip, QuantumSearchHybrid.pack, eq]

private theorem exact_mode (d : Device A X K) (ρ : X → Density A)
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) (s : Modes ρ) :
    QuantumSearchHybrid.success (reader d (state ρ s) ((spectral (ρ s.1)).unit s.2.1)) 1 s.1 = 1 := by
  have good := (born_spectral d (ρ s.1) 1 s.1).symm.trans (perfect s.1)
  have pos : 0 < (spectral (ρ s.1)).weight s.2.1 :=
    lt_of_le_of_ne ((spectral (ρ s.1)).nonneg _) (Ne.symm s.2.2)
  unfold QuantumSearchHybrid.success
  rw [← QuantumSearchRegister.final_eq]
  exact component_perfect d _ 1 _ good _ pos

/-- Phase-flipped eigenmodes from one perfect output are mutually orthogonal.
Modes with different perfect outputs are orthogonal after the common final isometry. -/
private theorem orthogonal (d : Device A X K) (ρ : X → Density A)
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) : Orthonormal ℂ (shifted d ρ) := by
  have off (s : Modes ρ) (i : X) (ne : i ≠ s.1) : d.steps 0 (shifted d ρ s) i = 0 :=
    concentrated (reader d (state ρ s) ((spectral (ρ s.1)).unit _)) s.1 (exact_mode d ρ perfect s) i ne
  constructor
  · intro s
    have h := QuantumSearchHybrid.normalized
      (reader d (state ρ s) ((spectral (ρ s.1)).unit _)) (some s.1) 1
    change ‖d.steps 0 (shifted d ρ s)‖ = 1 at h
    simpa only [LinearIsometry.norm_map] using h
  · rintro ⟨i,a⟩ ⟨j,b⟩ ne
    by_cases same : i = j
    · subst j
      have diff : a.1 ≠ b.1 := fun h => ne (by rw [Subtype.ext h])
      change ⟪QuantumSearchHybrid.flip i (d.load _),QuantumSearchHybrid.flip i (d.load _)⟫_ℂ = 0
      rw [flip_inner, d.load.inner_map_map]
      exact (ρ i).positive.1.eigenvectorBasis.orthonormal.2 diff
    · rw [← (d.steps 0).inner_map_map, PiLp.inner_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases eq : k=i
      · subst k; rw [off ⟨j,b⟩ i same, inner_zero_right]
      · rw [off ⟨i,a⟩ k eq, inner_zero_left]

private theorem overlap_mass (d : Device A X K) (ρ : X → Density A)
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) :
    (∑ s : Modes ρ, (1-2*‖d.load (state ρ s) s.1‖^2)^2) ≤ (Fintype.card A : ℝ) := by
  let v := shifted d ρ
  have ortho : Orthonormal ℂ v := orthogonal d ρ perfect
  have per (s : Modes ρ) :
      (1-2*‖d.load (state ρ s) s.1‖^2)^2 ≤ ∑ a, ‖⟪v s,d.load (mode a)⟫_ℂ‖^2 := by
    let z := state ρ s
    have unit : ‖z‖=1 := (spectral (ρ s.1)).unit _
    have inner := overlap_flip (d.load z) ((d.load.norm_map _).trans unit) s.1
    have coords := congrArg (fun y => ⟪v s,d.load y⟫_ℂ) (QuantumSearchRegister.expand z)
    simp only [map_sum,map_smul,inner_sum,inner_smul_right] at coords
    have bound := QuantumSearchRegister.combination z unit (fun a => ⟪v s,d.load (mode a)⟫_ℂ)
    change ‖∑ a, z a * ⟪v s,d.load (mode a)⟫_ℂ‖^2 ≤ _ at bound
    rw [coords] at bound
    change ⟪v s,d.load z⟫_ℂ = _ at inner
    simpa only [inner, Complex.norm_real, Real.norm_eq_abs, sq_abs] using bound
  calc
    _ ≤ ∑ s : Modes ρ, ∑ a : A, ‖⟪v s,d.load (mode a)⟫_ℂ‖^2 := Finset.sum_le_sum (fun s _ => per s)
    _ = ∑ a : A, ∑ s : Modes ρ, ‖⟪v s,d.load (mode a)⟫_ℂ‖^2 := Finset.sum_comm
    _ ≤ ∑ _ : A,(1:ℝ) := Finset.sum_le_sum (fun a _ => by
      simpa [mode_norm] using ortho.sum_inner_products_le (s:=Finset.univ) (d.load (mode a)))
    _ = _ := by simp

private theorem count_bound {I : Type*} [Fintype I] (w : I → ℝ) (D : ℕ)
    (mass : (∑ s,w s) ≤ (D:ℝ)) (overlap : (∑ s,(1-2*w s)^2) ≤ (D:ℝ)) :
    Fintype.card I ≤ 4 * D := by
  let N : ℝ := Fintype.card I
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ)) (fun i => 1-2*w i)
  simp only [one_mul,one_pow,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at cs
  have bnd : (N-2*∑ s,w s)^2 ≤ N*D := cs.trans (mul_le_mul_of_nonneg_left overlap (Nat.cast_nonneg _))
  by_contra! small
  have gap : 4*(D:ℝ)<N := by dsimp [N]; exact_mod_cast small
  have h := pow_le_pow_left₀ (by dsimp [N]; positivity : 0 ≤ N/2)
    (show N/2 ≤ N-2*∑ s,w s by linarith) 2
  have positive : 0<N := lt_of_le_of_lt (by positivity) gap
  nlinarith only [h,bnd,mul_pos positive (sub_pos.mpr gap)]

/-- A perfectly recovered target of advice rank r is charged r times. -/
theorem rank_sum (d : Device A X K) (ρ : X → Density A) (perfect : ∀ i, born d (ρ i).op 1 i = 1) :
    (∑ i, (ρ i).op.rank) ≤ 4 * Fintype.card A := by
  have total := count_bound (fun s : Modes ρ => ‖d.load (state ρ s) s.1‖^2) (Fintype.card A)
    (input_mass d ρ) (overlap_mass d ρ perfect)
  rw [Fintype.card_sigma] at total
  simpa only [← Matrix.IsHermitian.rank_eq_card_non_zero_eigs] using total

theorem rank_positive (ρ : Density A) : 1 ≤ ρ.op.rank := by
  obtain ⟨j,live,_⟩ := supported (spectral ρ) (fun _ => 0)
  rw [ρ.positive.1.rank_eq_card_non_zero_eigs]
  exact Fintype.card_pos_iff.mpr ⟨⟨j, live.ne'⟩⟩

theorem rank_one_of_saturation (d : Device A X K) (ρ : X → Density A)
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) (full : Fintype.card X = 4 * Fintype.card A)
    (i : X) : (ρ i).op.rank = 1 := by
  have lower (j : X) (_ : j ∈ Finset.univ) := rank_positive (ρ j)
  have count : (∑ _ : X, (1:ℕ)) = 4 * Fintype.card A := by simpa using full
  have equal : (∑ _ : X, (1:ℕ)) = ∑ j, (ρ j).op.rank :=
    le_antisymm (Finset.sum_le_sum lower) ((rank_sum d ρ perfect).trans_eq count.symm)
  exact ((Finset.sum_eq_sum_iff_of_le lower).mp equal i (Finset.mem_univ _)).symm

/-- A trace-one operator of rank one is the projector onto a normalized ket. -/
theorem ket_of_rank_one (ρ : Density A) (one : ρ.op.rank = 1) :
    ∃ z : Memory A, ‖z‖=1 ∧ ρ.op = outer z := by
  obtain ⟨j,live,_⟩ := supported (spectral ρ) (fun _ => 0)
  have unique : Fintype.card (Active ρ) ≤ 1 := by
    rw [← ρ.positive.1.rank_eq_card_non_zero_eigs, one]
  have zero (k : A) (hk : k ≠ j) : (spectral ρ).weight k = 0 := by
    by_contra nz
    exact hk (congrArg Subtype.val ((Fintype.card_le_one_iff.mp unique) ⟨k,nz⟩ ⟨j,live.ne'⟩))
  have mass := (spectral ρ).mass
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk => zero k hk)] at mass
  refine ⟨(spectral ρ).ket j, (spectral ρ).unit j, ?_⟩
  rw [← spectral_matrix ρ, matrix, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun k _ hk => by rw [zero k hk]; simp), mass]
  simp

theorem pure_at_capacity (d : Device A X K) (ρ : X → Density A)
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) (full : Fintype.card X = 4 * Fintype.card A)
    (i : X) : ∃ z : Memory A, ‖z‖=1 ∧ (ρ i).op = outer z :=
  ket_of_rank_one (ρ i) (rank_one_of_saturation d ρ perfect full i)

/-- If every advice matrix has full rank, a single query can return at most four targets. -/
theorem full_rank_four [Nonempty A] (d : Device A X K) (ρ : X → Density A)
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) (full : ∀ i, (ρ i).op.rank = Fintype.card A) :
    Fintype.card X ≤ 4 := by
  have bound := rank_sum d ρ perfect
  simp only [full, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  exact Nat.le_of_mul_le_mul_right bound Fintype.card_pos

theorem binary_advice_floor {a n : ℕ}
    (d : Device (QuantumSearchAdvice.Bits a) (QuantumSearchAdvice.Bits (n+2)) K)
    (ρ : QuantumSearchAdvice.Bits (n+2) → Density (QuantumSearchAdvice.Bits a))
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) : n ≤ a := by
  have bound := density_exact_dimension d ρ perfect
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add] at bound
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  omega

theorem hundred_pure (d : Device (QuantumSearchAdvice.Bits 98) (QuantumSearchAdvice.Bits 100) K)
    (ρ : QuantumSearchAdvice.Bits 100 → Density (QuantumSearchAdvice.Bits 98))
    (perfect : ∀ i, born d (ρ i).op 1 i = 1) (i : QuantumSearchAdvice.Bits 100) :
    ∃ z : Memory (QuantumSearchAdvice.Bits 98), ‖z‖ = 1 ∧ (ρ i).op = outer z :=
  pure_at_capacity d ρ perfect (by norm_num [QuantumSearchAdvice.Bits, Fintype.card_fun]) i

end
end PhysicalPnp.QuantumSearchMixedAdvice
