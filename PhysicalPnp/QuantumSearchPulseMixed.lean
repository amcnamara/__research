import PhysicalPnp.QuantumSearchPulseDecision
import PhysicalPnp.QuantumSearchMixedAdviceDensity

/-! A held mixed advice state is identical for each marked/empty pair.
Its classical mixing label and any external purification are inaccessible
to the device. The probability is the ordinary trace against the pulled-back
accepting effect, with a common circuit and no restriction on ensemble size. -/
namespace PhysicalPnp.QuantumSearchPulse

open QuantumSearchHybrid (State pack)
open QuantumSearchRegister (Device Memory)
open QuantumSearchDecision (Measurement probability)
open QuantumSearchMixedAdvice (Ensemble Density)
open private gap from PhysicalPnp.QuantumSearchDecision

noncomputable section
variable {A J X K V H : Type*} [Fintype A] [DecidableEq A] [Fintype J] [Fintype X] [DecidableEq X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem weighted_sq (k : ℝ) (hk : 0≤k) (v : H) :
    ‖((Real.sqrt k:ℝ):ℂ) • v‖^2=k*‖v‖^2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hk]

private def weightedOutput (s : Ensemble A J) (m : Measurement V H) (u : J→V) : State J H :=
  pack fun j=>((Real.sqrt (s.weight j):ℝ):ℂ) • m.accept (u j)

omit [DecidableEq A] in
private theorem weighted_norm (s : Ensemble A J) (m : Measurement V H) (u : J→V) :
    ‖weightedOutput s m u‖^2=∑j,s.weight j*probability m (u j) := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl (fun j _=>weighted_sq _ (s.nonneg j) _)

omit [DecidableEq A] in
private theorem weighted_gap (s : Ensemble A J) (m : Measurement V H) (u v : J→V)
    (yes : 4/5≤∑j,s.weight j*probability m (u j)) (no : (∑j,s.weight j*probability m (v j))≤1/5) :
    1/5≤∑j,s.weight j*‖u j-v j‖^2 := by
  let idRead : Measurement (State J H) (State J H) := ⟨LinearMap.id,fun _=>le_rfl⟩
  have high : 4/5≤probability idRead (weightedOutput s m u) := by
    change 4/5≤‖weightedOutput s m u‖^2
    rwa [weighted_norm]
  have low : probability idRead (weightedOutput s m v)≤1/5 := by
    change ‖weightedOutput s m v‖^2≤1/5
    rwa [weighted_norm]
  apply (gap idRead _ _ high low).trans
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro j _
  change ‖((Real.sqrt (s.weight j):ℝ):ℂ) • m.accept (u j)-
    ((Real.sqrt (s.weight j):ℝ):ℂ) • m.accept (v j)‖^2≤_
  rw [←smul_sub,←map_sub,weighted_sq _ (s.nonneg j)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (m.contracts _) 2) (s.nonneg j)

def mixedProbability (d : Device A X K) (θ : ℕ→ℝ) (mark : X→Bool) (t : ℕ)
    (m : Measurement (State X K) H) (s : Ensemble A J) : ℝ :=
  ∑j,s.weight j*probability m (finalState d θ mark t (s.ket j))

theorem mixed_register (d : Device A X K) (θ : ℕ→ℝ) (t : ℕ) (m : Measurement (State X K) H)
    (s : X→Ensemble A J)
    (yes : ∀i,4/5≤mixedProbability d θ (single i) t m (s i))
    (no : ∀i,mixedProbability d θ empty t m (s i)≤1/5) :
    (Fintype.card X:ℝ)≤5*Fintype.card A*chordCost θ t^2 := by
  have each (i : X) : 1/5≤basisBudget d θ t i := by
    apply (weighted_gap (s i) m (fun j=>finalState d θ (single i) t ((s i).ket j))
      (fun j=>finalState d θ empty t ((s i).ket j)) (yes i) (no i)).trans
    calc
      _ ≤ ∑j,(s i).weight j*basisBudget d θ t i := Finset.sum_le_sum (fun j _=>
        mul_le_mul_of_nonneg_left (contribution d θ t i _ ((s i).unit j)) ((s i).nonneg j))
      _ = _ := by rw [←Finset.sum_mul,(s i).mass,one_mul]
  have bound := (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)).trans (reference_budget d θ t)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  linarith

section DensityReadout
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

def born (d : Device A X K) (θ : ℕ→ℝ) (mark : X→Bool) (t : ℕ)
    (m : Measurement (State X K) Y) (ρ : Matrix A A ℂ) : ℝ :=
  let L := m.accept.comp (finalState d θ mark t).toLinearMap
  (ρ*QuantumSearchMixedAdvice.gram L).trace.re

omit [DecidableEq X] in
theorem born_ensemble (d : Device A X K) (θ : ℕ→ℝ) (mark : X→Bool) (t : ℕ)
    (m : Measurement (State X K) Y) (s : Ensemble A J) :
    born d θ mark t m (QuantumSearchMixedAdvice.matrix s)=mixedProbability d θ mark t m s := by
  unfold born QuantumSearchMixedAdvice.matrix mixedProbability
  dsimp only
  rw [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,Matrix.trace_smul,QuantumSearchMixedAdvice.trace_outer,smul_eq_mul,←Complex.ofReal_mul]
  rfl

theorem density_register (d : Device A X K) (θ : ℕ→ℝ) (t : ℕ) (m : Measurement (State X K) Y)
    (ρ : X→Density A)
    (yes : ∀i,4/5≤born d θ (single i) t m (ρ i).op)
    (no : ∀i,born d θ empty t m (ρ i).op≤1/5) :
    (Fintype.card X:ℝ)≤5*Fintype.card A*chordCost θ t^2 := by
  apply mixed_register d θ t m (fun i=>QuantumSearchMixedAdvice.spectral (ρ i))
  · intro i
    simpa only [←born_ensemble,QuantumSearchMixedAdvice.spectral_matrix] using yes i
  · intro i
    simpa only [←born_ensemble,QuantumSearchMixedAdvice.spectral_matrix] using no i

end DensityReadout
end
end PhysicalPnp.QuantumSearchPulse
