import PhysicalPnp.WiringIntegerGround
import PhysicalPnp.WiringProbeExchange
import Mathlib.Data.Real.Basic

/-! Absolute resolution of the integer ground-energy measurement and a
continuous comparison on the identical junctions. -/
namespace PhysicalPnp.WiringIntegerGround

open SharingCircle (Order word rot)
open WiringNinePhase (Affine)

/-- At every size a squared-amplitude error strictly below one leaves a
threshold halfway between the first two possible integer energies. -/
theorem sensor (e p : Order n) {r : Fin n → ℤ} (known : Affine ℤ e p r) (reading : ℝ)
    (error : |reading-(ground e p known : ℝ)|<1) :
    reading<(n:ℝ)/3+1 ↔ HistoryCNF.BinarySAT (word e p) := by
  obtain ⟨yes,no⟩ := ground_gap e p known
  obtain ⟨neg,pos⟩ := abs_lt.mp error
  by_cases sat : HistoryCNF.BinarySAT (word e p)
  · have exact_ : 3*(ground e p known:ℝ)=n := by exact_mod_cast yes sat
    exact ⟨fun _ => sat,fun _ => by linarith⟩
  · have gap_ : (n:ℝ)+6≤3*(ground e p known:ℝ) := by exact_mod_cast no sat
    exact ⟨fun low => by exfalso; linarith,fun yes_ => (sat yes_).elim⟩

theorem continuous_identity (e p : Order n) (x : Fin n → ℝ) (ok : Affine ℝ e p x) :
    9*energy x=(n:ℝ)+∑ i,(3*x i-1)^2 := by
  have expand : (∑ i,(3*x i-1)^2)=9*energy x-6*(∑i,x i)+n := by
    calc (∑ i,(3*x i-1)^2) = ∑ i,(9*(x i)^2-6*x i+1) := Finset.sum_congr rfl (fun i _ => by ring)
         _ = _ := by simp [energy,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [expand]
  linarith [mass e p x ok]

theorem uniform (e p : Order n) : Affine ℝ e p (fun _ => 1/3) ∧
    energy (fun _ : Fin n => (1/3:ℝ))=(n:ℝ)/9 := by
  refine ⟨fun _ => by norm_num,?_⟩
  simp [energy,div_pow]
  ring

theorem continuous_minimum (e p : Order n) (x : Fin n → ℝ) (ok : Affine ℝ e p x) :
    (n:ℝ)/9≤energy x ∧ (energy x=(n:ℝ)/9 ↔ x=fun _ => 1/3) := by
  have eq := continuous_identity e p x ok
  have positive := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (3*x i-1))
  refine ⟨by linarith,?_,?_⟩
  · intro min_
    funext i
    have term := Finset.single_le_sum (f:=fun j => (3*x j-1)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change (3*x i-1)^2 ≤ ∑ j,(3*x j-1)^2 at term
    have vanishes : (3*x i-1)^2=0 := by linarith [sq_nonneg (3*x i-1)]
    have root := (sq_eq_zero_iff).mp vanishes
    linarith
  · rintro rfl
    exact (uniform e p).2

/-- The earlier twelve-station exchange attains both edges of the gap. A
single reading of five lies within a closed unit of both true minima. -/
theorem sharp :
    ∃ (p q : Order 12) (a b : Fin 12 → ℤ) (ha : Affine ℤ (rot 12) p a) (hb : Affine ℤ (rot 12) q b),
      HistoryCNF.BinarySAT (word (rot 12) p) ∧ ¬HistoryCNF.BinarySAT (word (rot 12) q) ∧
      ground (rot 12) p ha=4 ∧ ground (rot 12) q hb=6 := by
  let p := WiringProbeExchange.wiring true
  let q := WiringProbeExchange.wiring false
  have yes := (WiringProbeExchange.file_iff true).mpr rfl
  have no : ¬ HistoryCNF.BinarySAT (WiringProbeExchange.file false) :=
    fun h => Bool.noConfusion ((WiringProbeExchange.file_iff false).mp h)
  obtain ⟨a,aok⟩ := (SharingCircle.word_iff ..).mp yes
  obtain ⟨ha,_⟩ := boolean_energy _ _ a aok
  have hb := WiringProbeExchange.signed_rows
  refine ⟨p,q,_,_,ha,hb,yes,no,?_,?_⟩
  · have h : 3*(ground (rot 12) p ha : ℤ)=12 := (ground_gap _ _ ha).1 yes
    omega
  · have low : (12:ℤ)+6≤3*(ground (rot 12) q hb : ℤ) := (ground_gap _ _ hb).2 no
    have high : (ground (rot 12) q hb : ℤ)≤energy WiringProbeExchange.signed := minimal _ _ hb _ hb
    have witness : energy WiringProbeExchange.signed=6 := by decide
    rw [witness] at high
    omega

end PhysicalPnp.WiringIntegerGround
