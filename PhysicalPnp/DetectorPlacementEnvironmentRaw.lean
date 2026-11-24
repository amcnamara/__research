import PhysicalPnp.DetectorPlacementGatewayRaw
import PhysicalPnp.DetectorPlacementWorkspace

/-! Clean hidden bits as a resource for bounded visible detector moves on serialized
unique-solution CNFs. The same files have a metered, independently checked witness. -/
namespace PhysicalPnp.DetectorPlacement.EnvironmentRaw

open Kinetics (file)
open GatewayRaw (Instance)
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

noncomputable def upper (n b r t : ℕ) : ℝ :=
  ((2^b*(t*(2*n+3)^r) : ℕ):ℝ)/(2:ℝ)^n

private theorem work_volume (n L r d t : ℕ) (names : n≤L) (time : t≤2^d*(L+1)^d) :
    t*(2*n+3)^r≤2^(d+2*r)*(L+1)^(d+r) := by
  calc
    _ ≤ (2^d*(L+1)^d)*(4*(L+1))^r :=
      Nat.mul_le_mul time (Nat.pow_le_pow_left (by omega) r)
    _ = _ := by simp only [mul_pow,pow_add,pow_mul]; ring

/-- Deficit allowed by a dyadic success target, a polynomial horizon and the
indexed raw length. The last factor is the binary digit length of L+1. -/
def allowance (a d r L : ℕ) := a+d+2*r+(L+1).size*(d+r)

private theorem bit_cost (n b r t L a d : ℕ) (names : n≤L) (time : t≤2^d*(L+1)^d)
    (success : 1/(2:ℝ)^a ≤ upper n b r t) : n≤b+allowance a d r L := by
  have cross := (div_le_div_iff₀ (by positivity : (0:ℝ)<2^a) (by positivity : (0:ℝ)<2^n)).mp success
  have integer : 2^n≤2^a*(2^b*(t*(2*n+3)^r)) := by
    exact_mod_cast (by simpa only [one_mul,mul_comm] using cross :
      (2:ℝ)^n≤(2:ℝ)^a*((2^b*(t*(2*n+3)^r) : ℕ):ℝ))
  let l := (L+1).size
  have digit : L+1≤2^l := (Nat.lt_size_self _).le
  have vol := (work_volume n L r d t names time).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left digit (d+r)))
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2^n ≤ 2^a*(2^b*(t*(2*n+3)^r)) := integer
    _ ≤ 2^a*(2^b*(2^(d+2*r)*(2^l)^(d+r))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ vol)
    _ = 2^(a+(b+((d+2*r)+l*(d+r)))) := by simp only [pow_add,pow_mul]
    _ = 2^(b+allowance a d r L) := by congr 1; dsimp only [allowance,l]; omega

/-- For any fixed fraction of unprovided bits, the raw polynomial prefactor is
eventually smaller than the remaining configuration count by any prescribed factor. -/
private theorem small_fraction (r d h : ℕ) (pos : 0<h) (ε : ℝ) (positive : 0<ε) :
    ∃ N : ℕ, ∀ k≥N, ∀ b t : ℕ, k+5≤h*(k+5-b) → t≤2^d*((file k).length+1)^d →
      upper (k+5) b r t<ε := by
  obtain ⟨a,tol⟩ := exists_nat_one_div_lt positive
  let C := (a+1)*2^(d+2*r)*(512*h^3)^(d+r)
  obtain ⟨N,large⟩ := Filter.eventually_atTop.mp (pow_dominates C (3*(d+r)))
  refine ⟨h*N,?_⟩
  intro k hk b t deficit time
  let g := k+5-b
  have hg : N≤g := by
    by_contra! tooSmall
    have lt := Nat.mul_lt_mul_of_pos_left tooSmall pos
    change k+5≤h*g at deficit
    omega
  have split : b+g=k+5 := by
    by_cases hb : b≤k+5
    · dsimp [g]; omega
    · have z : k+5-b=0 := by omega
      rw [z,Nat.mul_zero] at deficit
      omega
  have len := GatewayRaw.original_length k
  have enc : (file k).length+1 ≤ (512*h^3)*g^3 := by
    calc
      _ ≤ 64*(k+6)^3 := len.2
      _ ≤ 64*(2*(k+5))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = 512*(k+5)^3 := by ring
      _ ≤ 512*(h*g)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left deficit 3)
      _ = _ := by ring
  let V := t*(2*(k+5)+3)^r
  have small : (a+1)*V<2^g := by
    calc
      _ ≤ (a+1)*(2^(d+2*r)*(((file k).length+1)^(d+r))) :=
        Nat.mul_le_mul_left _ (work_volume _ _ _ _ _ len.1 time)
      _ ≤ (a+1)*(2^(d+2*r)*(((512*h^3)*g^3)^(d+r))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left enc _))
      _ = C*g^(3*(d+r)) := by simp only [C,mul_pow,pow_mul]; ring
      _ < _ := large g hg
  have strict : (a+1)*(2^b*V)<2^(k+5) := by
    calc
      _ = 2^b*((a+1)*V) := by ring
      _ < 2^b*2^g := Nat.mul_lt_mul_of_pos_left small (by positivity)
      _ = _ := by rw [←pow_add,split]
  have realBound : ((a:ℝ)+1)*((2^b*V:ℕ):ℝ)<(2:ℝ)^(k+5) := by exact_mod_cast strict
  apply lt_trans _ tol
  apply (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^(k+5)) (by positivity : (0:ℝ)<a+1)).mpr
  change ((2^b*V:ℕ):ℝ)*((a:ℝ)+1)<1*(2:ℝ)^(k+5)
  simpa only [one_mul,mul_comm] using realBound

/-- Each positive joint transition may alter the hidden bits without any distance
restriction. Its visible detector move has radius at most r. The initial workspace
law can depend on the visible spare-sign arrangement. -/
structure Run {n : ℕ} (F : Std.Sat.CNF (Fin n)) (b r : ℕ) where
  β : ℝ
  nonnegative : 0≤β
  cond : Pattern n→(Fin b→Bool)→ℝ
  prob_nonneg : ∀ S a, 0≤cond S a
  normalized : ∀ S, ∑ a,cond S a=1
  steps : List (GibbsBarrier.Kernel (Environment.Joint n (Fin b→Bool)))
  localMoves : ∀ K∈steps, Environment.bounded K r
  invariant : ∀ K∈steps, Environment.stable F β Workspace.uniform K

noncomputable def Run.hit {F : Std.Sat.CNF (Fin n)} (R : Run F b r) :=
  Environment.scheduleHit F (Workspace.joint n R.cond) R.steps

theorem Run.bound {F : Std.Sat.CNF (Fin n)} (R : Run F b r)
    (unique : (ClauseFrontierForest.models F).card=1) : R.hit≤upper n b r R.steps.length := by
  have h := Workspace.dimension_bound F unique R.β R.nonnegative R.cond R.prob_nonneg
    R.normalized R.steps r R.localMoves R.invariant
  simpa only [Run.hit,upper,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using h

/-- On these specific words, success of at least 2⁻ᵃ forces the clean workspace
to be within a logarithmic additive deficit of the original k+5 dense variables.
The same instance returns a public, independently accepted raw witness. -/
theorem necessary_bits (k a d r : ℕ) : ∃ p, Instance k p ∧
    ∀ (b : ℕ) (R : Run p.formula b r), R.steps.length≤2^d*((file k).length+1)^d →
      1/(2:ℝ)^a≤R.hit → k+5≤b+allowance a d r (file k).length := by
  obtain ⟨p,I⟩ := GatewayRaw.instance_exists k
  refine ⟨p,I,?_⟩
  intro b R time worked
  have h := worked.trans (R.bound I.unique)
  apply bit_cost (k+5) b r _ _ a d (GatewayRaw.original_length k).1 time
  simpa only [I.dimension] using h

/-- A single additive-deficit allowance for a chosen polynomial clock at every
raw input in the family. In particular, setting a=1 covers success of one half. -/
theorem necessary_polynomial (a r : ℕ) (clock : Polynomial ℕ) : ∃ d : ℕ, ∀ k : ℕ,
    ∃ p, Instance k p ∧ ∀ (b : ℕ) (R : Run p.formula b r),
      R.steps.length≤clock.eval (file k).length → 1/(2:ℝ)^a≤R.hit →
      k+5≤b+allowance a d r (file k).length := by
  obtain ⟨d,major⟩ := GatewayRaw.clock_majorant clock
  refine ⟨d,?_⟩
  intro k
  obtain ⟨p,I,bits⟩ := necessary_bits k a d r
  exact ⟨p,I,fun b R time worked=>bits b R (time.trans (major _)) worked⟩

/-- Every fixed positive missing fraction suffices for a vanishing chance of hitting
the layout. The original-bit-length cutoff works simultaneously for all hidden
initializations, nonnegative temperatures, and eligible preset schedules. -/
theorem cofinal_polynomial (r h : ℕ) (fraction : 0<h) (clock : Polynomial ℕ) (ε : ℝ)
    (positive : 0<ε) : ∃ L₀ : ℕ, ∀ k : ℕ, L₀≤(file k).length → ∃ p, Instance k p ∧
      ∀ (b : ℕ) (R : Run p.formula b r), p.names.length≤h*(p.names.length-b) →
        R.steps.length≤clock.eval (file k).length → R.hit<ε := by
  obtain ⟨d,major⟩ := GatewayRaw.clock_majorant clock
  obtain ⟨N,eventual⟩ := small_fraction r d h fraction ε positive
  refine ⟨64*(N+6)^3,?_⟩
  intro k long
  have after : N≤k := by
    by_contra! before
    have h := (GatewayRaw.original_length k).2.trans
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega : k+6≤N+6) 3))
    omega
  obtain ⟨p,I⟩ := GatewayRaw.instance_exists k
  refine ⟨p,I,?_⟩
  intro b R lost time
  apply (R.bound I.unique).trans_lt
  have gap : k+5≤h*(k+5-b) := by simpa only [I.dimension] using lost
  simpa only [I.dimension] using eventual k after b _ gap (time.trans (major _))

theorem half_workspace (r : ℕ) (clock : Polynomial ℕ) (ε : ℝ) (positive : 0<ε) :
    ∃ L₀ : ℕ, ∀ k : ℕ, L₀≤(file k).length → ∃ p, Instance k p ∧
      ∀ (b : ℕ) (R : Run p.formula b r), b≤p.names.length/2 →
        R.steps.length≤clock.eval (file k).length → R.hit<ε := by
  obtain ⟨L₀,result⟩ := cofinal_polynomial r 2 (by decide) clock ε positive
  refine ⟨L₀,?_⟩
  intro k large
  obtain ⟨p,I,limit⟩ := result k large
  exact ⟨p,I,fun b R half time=>limit b R (by omega) time⟩

end PhysicalPnp.DetectorPlacement.EnvironmentRaw
