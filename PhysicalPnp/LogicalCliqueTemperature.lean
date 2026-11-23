import PhysicalPnp.VerifierGibbsBarrier
import PhysicalPnp.CliquePaddingEquilibrium

/-! Fixed-temperature preparation on the logical graph, where a clique spin has
a growing number of neighbors. The routed lattice has a separate entropy count. -/

namespace PhysicalPnp.LogicalCliqueTemperature

open LocalReferenceSpin (Formula)
open VerifierCliquePadding
open VerifierActivationBarrier (initial initial_energy logical_crossing)
open GibbsBarrier (Kernel hit Subinvariant)

abbrev Assignment (F : Formula d) (k : ℕ) := Sites F k → Bool
abbrev Better (F : Formula d) (k : ℕ) (s : Assignment F k) := logical F k s < logical F k (initial F k)
def height (k : ℕ) := 2*k*(k+1)-1

theorem barrier (F : Formula d) (k : ℕ) :
    GibbsBarrier.Barrier (fun (a b : Assignment F k) => hammingDist a b ≤ 1) (initial F k) (Better F k)
      (fun x => logical F k (initial F k)+height k ≤ logical F k x) := by
  intro t q init steps h
  change logical F k (q (Fin.last t)) < logical F k (initial F k) at h
  rw [initial_energy] at h ⊢
  by_cases zero : k=0
  · refine ⟨0,?_⟩
    change IsingGrid.offset F+1+height k ≤ logical F k (q 0)
    rw [init,initial_energy]
    simp [height,zero]
  · obtain ⟨j,peak⟩ := logical_crossing F k 1 k (by omega) q init
      (fun i => by simpa only [hammingDist_comm (q i.succ)] using steps i) h
    rw [show 2*k+1-k=k+1 by omega] at peak
    refine ⟨j,?_⟩
    change IsingGrid.offset F+1+(2*k*(k+1)-1) ≤ logical F k (q j)
    have pos : 0<2*k*(k+1) := by positivity
    omega

theorem states (F : Formula d) (k : ℕ) : Fintype.card (Assignment F k) = 2^nv F k := by
  simp only [Assignment,Fintype.card_fun,Fintype.card_bool,Fintype.card_congr (labels F k),Fintype.card_fin]

private theorem entropy (F : Formula d) {k : ℕ} (size : IsingSelectorRecords.n F ≤ k) (large : 4 ≤ k) :
    nv F k+k^2 ≤ height k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  unfold nv height
  have big : IsingSelectorRecords.n F + 2*(2*(4+j))+(4+j)^2+1 ≤ 2*(4+j)*(4+j+1) := by
    nlinarith only [size,Nat.zero_le j,Nat.zero_le (j*j)]
  omega

/-- At constant fugacity one half, once k covers the original vertex count,
an exponential-in-k² waiting-time bound survives the entire logical state count. -/
theorem finite_time (F : Formula d) (k t : ℕ) (size : IsingSelectorRecords.n F ≤ k) (large : 4 ≤ k)
    (K : Kernel (Assignment F k)) (localSteps : ∀ a b, 0<K.prob a b → hammingDist a b ≤ 1)
    (inv : Subinvariant K (fun a => (1/2 : ℝ)^(logical F k a))) :
    hit K (Better F k) t (initial F k) ≤ (t+1 : ℝ)/2^(k^2) := by
  have bound := GibbsBarrier.hit_bound K (logical F k) (initial F k) (Better F k) _ localSteps
    (by norm_num : 0<(1/2:ℝ)) (by norm_num) inv _ t (barrier F k)
  rw [states, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] at bound
  have capacity : (2:ℝ)^(nv F k)*(1/2:ℝ)^height k ≤ 1/(2:ℝ)^(k^2) := by
    rw [one_div_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (entropy F size large)
  apply bound.trans
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left capacity (by positivity : (0:ℝ)≤t+1)

theorem heat_bath (F : Formula d) (k t : ℕ) (size : IsingSelectorRecords.n F ≤ k) (large : 4 ≤ k)
    (law : GibbsSingleSpin.Law (Sites F k)) :
    hit (GibbsSingleSpin.randomScan (logical F k) (by norm_num : 0 < (1/2 : ℝ)) law)
      (Better F k) t (initial F k) ≤ (t+1 : ℝ)/2^(k^2) :=
  finite_time F k t size large _ (GibbsSingleSpin.randomScan_support _ _ law)
    (fun a => (GibbsSingleSpin.randomScan_preserves _ _ law a).le)

end PhysicalPnp.LogicalCliqueTemperature
