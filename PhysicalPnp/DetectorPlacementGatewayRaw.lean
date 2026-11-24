import PhysicalPnp.DetectorPlacementLocality
import PhysicalPnp.FixedSearchClockedDescription

/-! Size and witness accounting on the actual serialized forest family for local
detector dynamics. The public solver emits a native-verifier-accepted mask. -/
namespace PhysicalPnp.DetectorPlacement.GatewayRaw

open ClauseFrontierForest (models)
open Kinetics (file)
open private packed length_bound from PhysicalPnp.DetectorPlacementKinetics
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy
open private power_bound from PhysicalPnp.FixedSearchClockedDescription

/-- Indexed raw parser, solver, occurrence-mask writer and independent verifier
check, all run on the same word that specifies the detector experiment. -/
def PublicWitness (w : Word) : Prop :=
  (ClauseFrontierForest.RawWork.report w).work≤1000000000*(w.length+1)^7 ∧
    ∃ mask : Word, (ClauseFrontierForest.RawWork.report w).value=some mask ∧
      BinarySATVerifier.accepts w mask=true

theorem public_witness (k : ℕ) : PublicWitness (file k) := by
  obtain ⟨p,parsed,_,ok,_⟩ := packed k
  obtain ⟨_,_,_,_,hit⟩ := ClauseFrontierForestControl.file k true
  have yes : (ClauseFrontierForest.RawWork.report (file k)).value.isSome=true := by
    rw [ClauseFrontierForest.RawWork.report_value]
    exact hit
  obtain ⟨mask,found⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨ClauseFrontierForest.RawWork.certified_work _ _ parsed ok,mask,found,
    ClauseFrontierForest.RawWork.checked _ _ found⟩

/-- Both estimates refer to the complete binary encoding, inclusive of framing
and numeric names. The lengths are unbounded as the family index grows. -/
theorem original_length (k : ℕ) :
    k+5≤(file k).length ∧ (file k).length+1≤64*(k+6)^3 := by
  obtain ⟨p,parsed,dim,_,_⟩ := packed k
  exact ⟨dim ▸ (SpectralRawFormula.parameter_bounds _ _ parsed).1,length_bound k⟩

/-- Domination of the entire polynomial in file length and in the size of the
physical neighborhood. The threshold is independent of the transition law. -/
theorem numerator_cofinal (r C d A : ℕ) : ∃ N : ℕ, ∀ k≥N,
    A*(C*((file k).length+1)^d)*((r+1)*(2*(k+5)+3)^r)<2^(k+5) := by
  let coeff := A*C*(r+1)*512^d*3^r
  obtain ⟨N,large⟩ := Filter.eventually_atTop.mp (pow_dominates coeff (3*d+r))
  refine ⟨N,?_⟩
  intro k hk
  have size : (file k).length+1 ≤ 512*(k+5)^3 := by
    calc
      _ ≤ 64*(k+6)^3 := (original_length k).2
      _ ≤ 64*(2*(k+5))^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = _ := by ring
  have sites : 2*(k+5)+3≤3*(k+5) := by omega
  calc
    _ ≤ A*(C*(512*(k+5)^3)^d)*((r+1)*(3*(k+5))^r) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A (Nat.mul_le_mul_left C (Nat.pow_le_pow_left size d)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sites r))
    _ = coeff*(k+5)^(3*d+r) := by
      simp only [coeff,mul_pow,pow_add,pow_mul]
      ring
    _ < _ := large (k+5) (by omega)

/-- The arithmetic estimate is uniform over all earlier observation horizons,
including zero, and vanishes to every requested positive tolerance. -/
theorem fraction_cofinal (r C d : ℕ) (ε : ℝ) (positive : 0<ε) :
    ∃ N : ℕ, ∀ k≥N, ∀ t : ℕ, t≤C*((file k).length+1)^d →
      (t:ℝ)*(((r+1)*(2*(k+5)+3)^r : ℕ):ℝ)/(2:ℝ)^(k+5)<ε := by
  obtain ⟨a,tol⟩ := exists_nat_one_div_lt positive
  obtain ⟨N,large⟩ := numerator_cofinal r C d (a+1)
  refine ⟨N,?_⟩
  intro k hk t early
  let v := (r+1)*(2*(k+5)+3)^r
  have small : (a+1)*t*v < 2^(k+5) :=
    (Nat.mul_le_mul_right v (Nat.mul_le_mul_left (a+1) early)).trans_lt (large k hk)
  have cast : ((a:ℝ)+1)*(t:ℝ)*(v:ℝ)<(2:ℝ)^(k+5) := by exact_mod_cast small
  apply lt_trans _ tol
  apply (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^(k+5)) (by positivity : (0:ℝ)<a+1)).mpr
  change (t:ℝ)*(v:ℝ)*((a:ℝ)+1) < 1*(2:ℝ)^(k+5)
  simpa only [one_mul,mul_comm,mul_left_comm,mul_assoc] using cast

/-- A single parsed file supplies the physical system, a unique accepted assignment,
and a polynomial-cost classical witness checked on the original binary word. -/
structure Instance (k : ℕ) (p : SpectralRawFormula.Packed) : Prop where
  parsed : SpectralRawFormula.parse (file k)=some p
  dimension : p.names.length=k+5
  unique : (models p.formula).card=1
  witness : PublicWitness (file k)

theorem instance_exists (k : ℕ) : ∃ p, Instance k p := by
  obtain ⟨p,parsed,dim,_,one⟩ := packed k
  exact ⟨p,parsed,dim,one,public_witness k⟩

/-- Uniformly sampled spare signs, a homogeneous Gibbs-subinvariant kernel and at
most r changed sites per positive transition. The inverse temperature is arbitrary. -/
theorem same_file (k : ℕ) : ∃ p, Instance k p ∧
    ∀ (β : ℝ), 0≤β → ∀ (K : GibbsBarrier.Kernel (Pattern p.names.length)) (r : ℕ),
      Locality.bounded K r → Locality.stable p.formula β K → ∀ t : ℕ,
      Locality.uniformHit p.formula K t ≤ (t:ℝ)*(2*(k+5)+3:ℕ)^r/(2:ℝ)^(k+5) := by
  obtain ⟨p,instanceData⟩ := instance_exists k
  refine ⟨p,instanceData,?_⟩
  intro β nonneg K r moves stable t
  simpa only [instanceData.dimension] using
    Locality.neighbor_bound p.formula instanceData.unique β nonneg K r moves stable t

/-- Temperature and update law may vary with the instance. Each run has a fixed
kernel, starts with uniform spare signs, and may use any horizon up to the cap. -/
def ShortRuns (p : SpectralRawFormula.Packed) (r cap : ℕ) (ε : ℝ) : Prop :=
  ∀ (β : ℝ), 0≤β → ∀ K : GibbsBarrier.Kernel (Pattern p.names.length),
    Locality.bounded K r → Locality.stable p.formula β K → ∀ t : ℕ, t≤cap →
      Locality.uniformHit p.formula K t<ε

/-- For fixed radius and any polynomial step budget in the original file length,
the probability of ever finding the unique perfect layout tends uniformly to zero. -/
theorem cofinal (r C d : ℕ) (ε : ℝ) (positive : 0<ε) :
    ∃ N : ℕ, ∀ k≥N, ∃ p, Instance k p ∧ ShortRuns p r (C*((file k).length+1)^d) ε := by
  obtain ⟨N,tiny⟩ := fraction_cofinal r C d ε positive
  refine ⟨N,?_⟩
  intro k hk
  obtain ⟨p,instanceData⟩ := instance_exists k
  refine ⟨p,instanceData,?_⟩
  intro β nonneg K moves stable t within
  have hit := Locality.gateway_bound p.formula instanceData.unique β nonneg K r moves stable t
  apply hit.trans_lt
  simpa only [instanceData.dimension] using tiny k hk t within

theorem clock_majorant (clock : Polynomial ℕ) :
    ∃ d : ℕ, ∀ L : ℕ, clock.eval L≤2^d*(L+1)^d := by
  obtain ⟨d,budget⟩ := power_bound clock
  refine ⟨d,fun L=>?_⟩
  calc
    _ ≤ (L+2)^d := budget L
    _ ≤ (2*(L+1))^d := Nat.pow_le_pow_left (by omega) _
    _ = _ := mul_pow ..

/-- Raw-length form for an arbitrary natural-coefficient polynomial clock. Every
sufficiently long member of this unbounded serialized family obeys the same tolerance. -/
theorem cofinal_polynomial (r : ℕ) (clock : Polynomial ℕ) (ε : ℝ) (positive : 0<ε) :
    ∃ L₀ : ℕ, ∀ k : ℕ, L₀≤(file k).length →
      ∃ p, Instance k p ∧ ShortRuns p r (clock.eval (file k).length) ε := by
  obtain ⟨d,major⟩ := clock_majorant clock
  obtain ⟨N,eventual⟩ := cofinal r (2^d) d ε positive
  refine ⟨64*(N+6)^3,?_⟩
  intro k long
  have after : N≤k := by
    by_contra! before
    have h : 64*(k+6)^3≤64*(N+6)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have upper := (original_length k).2
    omega
  obtain ⟨p,instanceData,hit⟩ := eventual k after
  exact ⟨p,instanceData,fun β nonneg K moves stable t early=>
    hit β nonneg K moves stable t (early.trans (major _))⟩

end PhysicalPnp.DetectorPlacement.GatewayRaw
