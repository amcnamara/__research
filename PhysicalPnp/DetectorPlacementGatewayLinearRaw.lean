import PhysicalPnp.DetectorPlacementGatewayRaw
import PhysicalPnp.DetectorPlacementLocalityLinear

/-! Substituting the true binary encoding length into the exponential hit bound
when the number of allowed flips is one fifth of the dense variable count. -/
namespace PhysicalPnp.DetectorPlacement.GatewayLinearRaw

open Kinetics (file)
open Filter Topology
open GatewayRaw (Instance ShortRuns)

theorem original_length (j : ℕ) :
    5*(j+1)≤(file (5*j)).length ∧ (file (5*j)).length+1≤13824*(j+1)^3 := by
  obtain ⟨lo,hi⟩ := GatewayRaw.original_length (5*j)
  refine ⟨by omega,?_⟩
  calc
    _ ≤ 64*(5*j+6)^3 := hi
    _ ≤ 64*(6*(j+1))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    _ = _ := by ring

/-- Multiply the raw-file polynomial by the geometric factor using the physical
radius j+1. No temperature or transition-kernel constants enter the threshold. -/
theorem fraction_cofinal (C d : ℕ) (ε : ℝ) (positive : 0<ε) :
    ∃ N : ℕ, ∀ j≥N, ∀ t : ℕ, t≤C*((file (5*j)).length+1)^d →
      (t:ℝ)*(2*(9/10:ℝ)^(j+1))<ε := by
  let B := C*13824^d
  have vanish : Tendsto (fun m : ℕ =>
      ((2*B:ℕ):ℝ)*((m:ℝ)^(3*d)*(9/10:ℝ)^m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (3*d) (r:=(9/10:ℝ))
      (by norm_num) (by norm_num)).const_mul ((2*B:ℕ):ℝ)
  obtain ⟨N,small⟩ := eventually_atTop.mp (vanish.eventually (Iio_mem_nhds positive))
  refine ⟨N,?_⟩
  intro j hj t early
  have cap : t≤B*(j+1)^(3*d) := by
    calc
      t ≤ C*((file (5*j)).length+1)^d := early
      _ ≤ C*(13824*(j+1)^3)^d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (original_length j).2 d)
      _ = _ := by simp only [B,mul_pow,pow_mul,mul_assoc]
  have term : (t:ℝ) ≤ (B:ℝ)*((j+1:ℕ):ℝ)^(3*d) := by exact_mod_cast cap
  calc
    _ ≤ ((B:ℝ)*((j+1:ℕ):ℝ)^(3*d))*(2*(9/10:ℝ)^(j+1)) :=
      mul_le_mul_of_nonneg_right term (by positivity)
    _ = ((2*B:ℕ):ℝ)*(((j+1:ℕ):ℝ)^(3*d)*(9/10:ℝ)^(j+1)) := by push_cast; ring
    _ < ε := small (j+1) (by omega)

/-- The allowed number of changes is exactly one fifth of the number of dense
variables. Sites may be selected anywhere in the detector installation. -/
theorem same_file (j : ℕ) : ∃ p, Instance (5*j) p ∧ p.names.length=5*(j+1) ∧
    ∀ (β : ℝ), 0≤β → ∀ K : GibbsBarrier.Kernel (Pattern p.names.length),
      Locality.bounded K (j+1) → Locality.stable p.formula β K → ∀ t : ℕ,
      Locality.uniformHit p.formula K t ≤ (t:ℝ)*(2*(9/10:ℝ)^(j+1)) := by
  obtain ⟨p,instanceData⟩ := GatewayRaw.instance_exists (5*j)
  have dim : p.names.length=5*(j+1) := by rw [instanceData.dimension]; omega
  exact ⟨p,instanceData,dim,Locality.linear_bound p.formula (j+1) dim instanceData.unique⟩

/-- A preset list may use different update kernels at different steps, all at the
same inverse temperature for that run. Its length is charged against the raw clock. -/
def ShortSchedules (p : SpectralRawFormula.Packed) (r cap : ℕ) (ε : ℝ) : Prop :=
  ∀ (β : ℝ), 0≤β → ∀ ks : List (GibbsBarrier.Kernel (Pattern p.names.length)),
    (∀ K∈ks, Locality.bounded K r) → (∀ K∈ks, Locality.stable p.formula β K) →
    ks.length≤cap → Locality.scheduleHit p.formula ks<ε

/-- Both the homogeneous chain and every eligible preset schedule fail with
probability tending to one. The ordinary checked witness and its indexed work
are provided by the same parsed instance, at every sufficiently long file. -/
theorem cofinal_polynomial (clock : Polynomial ℕ) (ε : ℝ) (positive : 0<ε) :
    ∃ L₀ : ℕ, ∀ j : ℕ, L₀≤(file (5*j)).length → ∃ p, Instance (5*j) p ∧
      p.names.length=5*(j+1) ∧ ShortRuns p (j+1) (clock.eval (file (5*j)).length) ε ∧
      ShortSchedules p (j+1) (clock.eval (file (5*j)).length) ε := by
  obtain ⟨d,major⟩ := GatewayRaw.clock_majorant clock
  obtain ⟨N,small⟩ := fraction_cofinal (2^d) d ε positive
  refine ⟨13824*(N+1)^3,?_⟩
  intro j long
  have after : N≤j := by
    by_contra! before
    have h : 13824*(j+1)^3≤13824*(N+1)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have upper := (original_length j).2
    omega
  have tiny (t : ℕ) (ht : t≤clock.eval (file (5*j)).length) :
      (t:ℝ)*(2*(9/10:ℝ)^(j+1))<ε :=
    small j after t (ht.trans (major _))
  obtain ⟨p,instanceData,dim,finite⟩ := same_file j
  refine ⟨p,instanceData,dim,?_,?_⟩
  · intro β nonneg K moves stable t ht
    exact (finite β nonneg K moves stable t).trans_lt (tiny t ht)
  · intro β nonneg ks moves stable early
    exact (Locality.schedule_linear p.formula (j+1) dim instanceData.unique β nonneg ks moves stable).trans_lt
      (tiny ks.length early)

end PhysicalPnp.DetectorPlacement.GatewayLinearRaw
