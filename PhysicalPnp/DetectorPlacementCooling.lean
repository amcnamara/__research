import PhysicalPnp.DetectorPlacementAccuracy
import PhysicalPnp.ClauseFrontierForestControl
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Count explicitly how many almost-perfect installations compete with
a perfect one in thermal equilibrium. The energy is the fraction of
listed pulses missed by a fixed layout. No mixing dynamics are assumed. -/
namespace PhysicalPnp.DetectorPlacement.Cooling

open Std.Sat DetectorPlacementMeasurement
open scoped BigOperators

def allowed (n : ℕ) : Finset (Pattern n) := Finset.univ.filter (fun S => S.card≤n+1)
def loss (F : CNF (Fin n)) (S : Pattern n) := missed (padded F) S
def ground (F : CNF (Fin n)) := (allowed n).filter fun S => loss F S=0
def shelf (n : ℕ) : Finset (Pattern n) := Finset.univ.image spare

theorem shelf_size (n : ℕ) : (shelf n).card=2^n := by
  have recover (x : Fin n→Bool) : value (spare x)=x := by
    funext i
    cases h : x i <;> simp [value,spare,signal,beacon,h]
  have inj : Function.Injective (spare (n:=n)) := fun _ _ eq =>
    (recover _).symm.trans ((congrArg value eq).trans (recover _))
  simp [shelf,Finset.card_image_of_injective _ inj]

theorem shelf_loss (F : CNF (Fin n)) (S : Pattern n) (mem : S∈shelf n) : S∈allowed n ∧ loss F S=1 := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
  exact ⟨by simp [allowed,spare_size],spare_misses F x⟩

theorem ground_size (F : CNF (Fin n)) : (ground F).card=(ClauseFrontierForest.models F).card := by
  have eq : ground F=Finset.univ.filter (fun S : Pattern n=>passes F S) := by
    ext S
    simp only [ground,allowed,Finset.mem_filter,Finset.mem_univ,true_and,passes_iff,loss]
    rw [missed_zero_iff]
    exact and_congr_right (fun _=>hit_padded F S)
  rw [eq,layout_count]

noncomputable def partition (F : CNF (Fin n)) (q : ℝ) := ∑ S ∈ allowed n,q^(loss F S)
noncomputable def success (F : CNF (Fin n)) (q : ℝ) := (ground F).card/partition F q

theorem split_partition (F : CNF (Fin n)) (q : ℝ) :
    partition F q = (ground F).card + ∑ S ∈ allowed n \ ground F,q^(loss F S) := by
  have sub : ground F ⊆ allowed n := Finset.filter_subset ..
  have one (S) (m : S∈ground F) : q^(loss F S)=1 := by rw [(Finset.mem_filter.mp m).2,pow_zero]
  have sum := Finset.sum_sdiff sub (f:=fun S=>q^(loss F S))
  rw [Finset.sum_congr rfl one] at sum
  simpa [partition,add_comm] using sum.symm

theorem weights (F : CNF (Fin n)) (q : ℝ) (lo : 0≤q) (hi : q≤1) :
    (ground F).card + 2^n*q ≤ partition F q ∧
    partition F q ≤ (ground F).card + 2^(2*n+2)*q := by
  rw [split_partition]
  constructor <;> apply add_le_add_left
  · have sub : shelf n ⊆ allowed n \ ground F := by
      intro S h
      obtain ⟨valid,one⟩ := shelf_loss F S h
      exact Finset.mem_sdiff.mpr ⟨valid,fun zero=>by rw [(Finset.mem_filter.mp zero).2] at one; contradiction⟩
    have sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun S=>q^(loss F S)) sub
      (fun _ _ _=>pow_nonneg lo _)
    have eq (S) (h : S∈shelf n) : q^(loss F S)=q := by rw [(shelf_loss F S h).2,pow_one]
    rw [Finset.sum_congr rfl eq] at sum
    simpa [shelf_size] using sum
  · have each (S) (m : S∈allowed n \ ground F) : q^(loss F S)≤q := by
      obtain ⟨cap,out⟩ := Finset.mem_sdiff.mp m
      have ne : loss F S≠0 := fun eq=>out (Finset.mem_filter.mpr ⟨cap,eq⟩)
      simpa only [pow_one] using pow_le_pow_of_le_one lo hi (Nat.one_le_iff_ne_zero.mpr ne)
    have size : (allowed n \ ground F).card ≤ 2^(2*n+2) := by
      simpa [Pattern,Site,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]
        using (allowed n \ ground F).card_le_univ
    have bound := Finset.sum_le_sum each
    have scaled := mul_le_mul_of_nonneg_right (show (((allowed n \ ground F).card : ℕ):ℝ) ≤ 2^(2*n+2)
      from by exact_mod_cast size) lo
    exact bound.trans (by simpa using scaled)

theorem unique_upper (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (q : ℝ) (lo : 0≤q) (hi : q≤1) : success F q ≤ 1/(1+2^n*q) := by
  have one := (ground_size F).trans unique
  have low := (weights F q lo hi).1
  rw [success,one,Nat.cast_one]
  simp only [one,Nat.cast_one] at low
  exact one_div_le_one_div_of_le (by positivity) low

/-- Retaining half the equilibrium mass on a unique perfect design forces
the single-miss Boltzmann factor to be at most 2^(-n). -/
theorem necessary (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (q : ℝ) (lo : 0≤q) (hi : q≤1) (half : 1/2≤success F q) : 2^n*q ≤ 1 := by
  have one := (ground_size F).trans unique
  have low := (weights F q lo hi).1
  simp only [one,Nat.cast_one] at low
  have pos : 0<partition F q := by linarith [show (0:ℝ)≤2^n*q from by positivity]
  rw [success,one,Nat.cast_one,le_div_iff₀ pos] at half
  linarith

/-- The total number of installations gives a sufficient temperature scale
on every positive file, even when it has a single optimal configuration. -/
theorem sufficient (F : CNF (Fin n)) (yes : 0<(ClauseFrontierForest.models F).card)
    (q : ℝ) (lo : 0≤q) (hi : q≤1) (cold : 2^(2*n+2)*q ≤ 1) : 1/2≤success F q := by
  have yesG : (1:ℝ) ≤ (ground F).card := by exact_mod_cast (ground_size F).symm ▸ yes
  obtain ⟨lower,upper⟩ := weights F q lo hi
  have pos : 0<partition F q := by linarith [show (0:ℝ)≤2^n*q from by positivity]
  rw [success,le_div_iff₀ pos]
  linarith

noncomputable def factor (F : CNF (Fin n)) (beta : ℝ) := Real.exp (-beta/(padded F).length)

private theorem cost_iff (F : CNF (Fin n)) (d : ℕ) (beta : ℝ) :
    2^d*factor F beta ≤ 1 ↔ ((padded F).length:ℝ)*(d*Real.log 2)≤beta := by
  have M : (0:ℝ)<(padded F).length := by exact_mod_cast List.length_pos_iff.mpr (padded_ne_nil F)
  have expo : (2:ℝ)^d = Real.exp (d*Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [factor,expo,←Real.exp_add,Real.exp_le_one_iff]
  rw [neg_div,←sub_eq_add_neg,sub_nonpos,le_div_iff₀ M]
  rw [mul_comm (d*Real.log 2)]


private theorem factor_le_one (F : CNF (Fin n)) (beta : ℝ) (nonneg : 0≤beta) : factor F beta ≤1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem temperature (F : CNF (Fin n)) (unique : (ClauseFrontierForest.models F).card=1)
    (beta : ℝ) (nonneg : 0≤beta) :
    (1/2≤success F (factor F beta) → (padded F).length*(n*Real.log 2)≤beta) ∧
    ((padded F).length*((2*n+2:ℕ)*Real.log 2)≤beta → 1/2≤success F (factor F beta)) := by
  have lo : 0≤factor F beta := (Real.exp_pos _).le
  have hi := factor_le_one F beta nonneg
  exact ⟨fun half=>(cost_iff F n beta).mp (necessary F unique _ lo hi half),fun cold=>
    sufficient F (by omega) _ lo hi ((cost_iff F _ beta).mpr cold)⟩

theorem raw_sufficient (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (yes : 0<(ClauseFrontierForest.models p.formula).card) (beta : ℝ)
    (cold : (4*(w.length:ℝ)+2)*((2*w.length+2)*Real.log 2) ≤ beta) :
    1/2≤success p.formula (factor p.formula beta) := by
  have M : ((padded p.formula).length:ℝ) ≤ 4*w.length+2 := by exact_mod_cast (raw_pulses w p parsed).1
  have sizes := SpectralRawFormula.parse_budget w p parsed
  have sites : ((2*p.names.length+2:ℕ):ℝ) ≤ 2*w.length+2 := by
    exact_mod_cast (by omega : 2*p.names.length+2≤2*w.length+2)
  have log2 : (0:ℝ)≤Real.log 2 := Real.log_nonneg (by norm_num)
  have nonneg : 0≤beta := le_trans (by positivity) cold
  apply sufficient _ yes _ (Real.exp_pos _).le (factor_le_one _ _ nonneg)
  apply (cost_iff p.formula _ beta).mpr
  apply le_trans _ cold
  gcongr

theorem addressed (k : ℕ) (beta : ℝ) (nonneg : 0≤beta) :
    let F := ClauseFrontierForestControl.formula k true
    1/2≤success F (factor F beta) → (padded F).length*((k+5:ℕ)*Real.log 2)≤beta := by
  let F := ClauseFrontierForestControl.formula k true
  have one : (ClauseFrontierForest.models F).card=1 := ClauseFrontierForestControl.model_count k true
  simpa [ClauseFrontierForestControl.width,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using
    (temperature F one beta nonneg).1

end PhysicalPnp.DetectorPlacement.Cooling
