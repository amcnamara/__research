import PhysicalPnp.QuantumSearchRegister

/-! Deciding whether a marked word exists. Each yes/no pair has the same
prepared memory, measurement and evolution. Only the oracle differs. The
experiment allows any accepting subspace or, more generally, a linear
contraction whose squared output norm is the acceptance probability. -/

namespace PhysicalPnp.QuantumSearchDecision

open QuantumSearchHybrid (State Reader run distance)
open private rss_sq from PhysicalPnp.QuantumSearchHybrid
noncomputable section
variable {X S K H : Type*} [Fintype X] [DecidableEq X] [Fintype S]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup H] [NormedSpace ℂ H]

structure Measurement (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] where
  accept : V→ₗ[ℂ] H
  contracts : ∀v,‖accept v‖≤‖v‖

def probability {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (m : Measurement V H) (v : V) : ℝ := ‖m.accept v‖^2

private theorem gap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (m : Measurement V H) (u v : V) (high : 4/5≤probability m u)
    (low : probability m v≤1/5) : 1/5≤‖u-v‖^2 := by
  let s := Real.sqrt (1/5)
  have root : s^2=1/5 := Real.sq_sqrt (by norm_num)
  have pos : 0≤s := Real.sqrt_nonneg _
  change 4/5≤‖m.accept u‖^2 at high
  change ‖m.accept v‖^2≤1/5 at low
  have hi : 2*s≤‖m.accept u‖ := by nlinarith [norm_nonneg (m.accept u)]
  have lo : ‖m.accept v‖≤s := by nlinarith [norm_nonneg (m.accept v)]
  have change := norm_sub_norm_le (m.accept u) (m.accept v)
  rw [←map_sub] at change
  have sep : s≤‖u-v‖ := by linarith [m.contracts (u-v)]
  exact root ▸ pow_le_pow_left₀ pos sep 2

theorem squared_hybrid (r : Reader X K) (t : ℕ) : (∑i,distance r t i^2)≤4*(t:ℝ)^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (QuantumSearchHybrid.hybrid r t) 2
  change QuantumSearchHybrid.rss (distance r t)^2≤_ at h
  rw [rss_sq] at h
  linarith

/-- A classical side record may depend arbitrarily on the hidden address.
It has to be identical between the empty oracle and its marked partner. -/
theorem records (code : X→S) (r : S→Reader X K) (m : S→Measurement (State X K) H) (t : ℕ)
    (yes : ∀i,4/5≤probability (m (code i)) (run (r (code i)) (some i) t))
    (no : ∀i,probability (m (code i)) (run (r (code i)) none t)≤1/5) :
    (Fintype.card X:ℝ)≤20*Fintype.card S*(t:ℝ)^2 := by
  have bound : (∑_ : X,(1/5:ℝ))≤∑_ : S,4*(t:ℝ)^2 := calc
    _ ≤ ∑i,distance (r (code i)) t i^2 := Finset.sum_le_sum (fun i _=>gap _ _ _ (yes i) (no i))
    _ ≤ ∑i : X,∑s : S,distance (r s) t i^2 := Finset.sum_le_sum (fun i _=>
      Finset.single_le_sum (f:=fun s=>distance (r s) t i^2) (fun s _=>sq_nonneg _) (Finset.mem_univ (code i)))
    _ = ∑s : S,∑i : X,distance (r s) t i^2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun s _=>squared_hybrid (r s) t)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
  linarith

theorem hundred_no_record (r : Reader (QuantumSearchAdvice.Bits 100) K)
    (m : Measurement (State (QuantumSearchAdvice.Bits 100) K) H) (t : ℕ)
    (yes : ∀i,4/5≤probability m (run r (some i) t)) (no : probability m (run r none t)≤1/5) :
    250000000000000<t := by
  have h := records (fun _=>()) (fun _=>r) (fun _=>m) t yes (fun _=>no)
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_unit,Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat,mul_one] at h
  by_contra! small
  have upper : (t:ℝ)≤250000000000000 := by exact_mod_cast small
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg t) upper 2]

end
end PhysicalPnp.QuantumSearchDecision
