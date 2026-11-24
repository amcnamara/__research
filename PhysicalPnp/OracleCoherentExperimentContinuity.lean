import PhysicalPnp.OracleCoherentExperimentWorlds
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Finite observation still admits an arbitrarily small gap when individual
length expectations diverge. Square-summability now supplies a cutoff specific
to the experiment and tolerance. -/
namespace PhysicalPnp.OracleCoherentExperiment

open OraclePhysical (Oracle)
open QuantumCausalPerturbation (score_lipschitz)
noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- All but an arbitrarily small amount of squared norm is carried by a
finite set of address blocks, even if their length expectation diverges. -/
theorem single_state_cutoff (x : State K) (δ : ℝ) (pos : 0 < δ) :
    ∃ B : ℕ, ∀ a base : Oracle, Agrees B a base →
      ‖query a x - query base x‖ ≤ δ := by
  have summable : Summable (fun w : Word => ‖x w‖^(2:ℕ)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num)
  obtain ⟨S,small⟩ := summable_iff_vanishing_norm.mp summable (δ^2/4) (by positivity)
  refine ⟨S.sup List.length, fun a base same => ?_⟩
  let d := query a x - query base x
  apply lp.norm_le_of_forall_sum_le (by norm_num) pos.le
  intro s
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  change (∑ w ∈ s, ‖d w‖^2) ≤ δ^2
  let t := s.filter (fun w => w ∉ S)
  have disjoint : Disjoint t S := Finset.disjoint_left.mpr (fun _ h => (Finset.mem_filter.mp h).2)
  have tail := small t disjoint
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun w _ => sq_nonneg ‖x w‖)] at tail
  have trim : (∑ w ∈ t, ‖d w‖^2) = ∑ w ∈ s, ‖d w‖^2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w ws wt
    have member : w ∈ S := by
      by_contra h
      exact wt (Finset.mem_filter.mpr ⟨ws,h⟩)
    have eq := query_word_congr a base x w (same w (Finset.le_sup (f := List.length) member))
    change ‖query a x w - query base x w‖^2 = 0
    simp [eq]
  rw [← trim]
  calc
    _ ≤ ∑ w ∈ t, 4 * ‖x w‖^2 := by
      apply Finset.sum_le_sum
      intro w _
      have gap := norm_sub_le (query a x w) (query base x w)
      rw [query_word_norm, query_word_norm] at gap
      have sq := pow_le_pow_left₀ (norm_nonneg _) gap 2
      change ‖query a x w - query base x w‖^2 ≤ _
      linarith only [sq, show (‖x w‖ + ‖x w‖)^2 = 4*‖x w‖^2 by ring]
    _ ≤ δ^2 := by rw [← Finset.mul_sum]; linarith

/-- Every finite-query experiment is continuous at each reference memory for
the topology of agreement on bounded word lengths. -/
theorem reader_cutoff (r : Reader K) (base : Oracle) (T : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ B : ℕ, ∀ a : Oracle, Agrees B a base → ‖run r a T - run r base T‖ < ε := by
  induction T generalizing ε with
  | zero => exact ⟨0, fun _ _ => by simpa [run] using pos⟩
  | succ t ih =>
    obtain ⟨P,old⟩ := ih (ε/2) (by positivity)
    obtain ⟨Q,last⟩ := single_state_cutoff (run r base t) (ε/2) (by positivity)
    refine ⟨max P Q, fun a same => ?_⟩
    have near := old a (fun w h => same w (h.trans (le_max_left _ _)))
    have finish := last a base (fun w h => same w (h.trans (le_max_right _ _)))
    rw [run, run, ← map_sub, LinearIsometry.norm_map]
    have tri := norm_sub_le_norm_sub_add_norm_sub (query a (run r a t))
      (query a (run r base t)) (query base (run r base t))
    rw [← map_sub, LinearIsometry.norm_map] at tri
    linarith

/-- A finite collection with arbitrary workspaces and normalizable states,
an arbitrary prior memory prefix, and strictly positive observation tolerance. -/
theorem finite_states {I : Type*} [Fintype I] (H : I → Type*) [∀i, NormedAddCommGroup (H i)]
    [∀i, InnerProductSpace ℂ (H i)] (p : ∀i, Experiment (H i)) (base : Oracle)
    (prior : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ a b : Oracle, Agrees prior a base ∧ Agrees prior b base ∧
      PaddedOracle.EqualClasses a ∧ ¬PaddedOracle.EqualClasses b ∧
      ∀ i, ‖run (p i).reader a (p i).queries - run (p i).reader b (p i).queries‖ < ε := by
  classical
  choose B close using fun i => reader_cutoff (p i).reader base (p i).queries (ε/2) (by positivity)
  let shared := max prior (Finset.univ.sup B)
  obtain ⟨a,b,left,right,collapse,hard,_⟩ := opposite base shared
  refine ⟨a,b,fun w h => left w (h.trans (le_max_left _ _)),
    fun w h => right w (h.trans (le_max_left _ _)),collapse,hard,fun i => ?_⟩
  have fits : B i ≤ shared := (Finset.le_sup (f := B) (Finset.mem_univ i)).trans (le_max_right _ _)
  have first := close i a (fun w h => left w (h.trans fits))
  have second := close i b (fun w h => right w (h.trans fits))
  have tri := norm_sub_le_norm_sub_add_norm_sub (run (p i).reader a (p i).queries)
    (run (p i).reader base (p i).queries) (run (p i).reader b (p i).queries)
  rw [norm_sub_rev (run (p i).reader base (p i).queries) (run (p i).reader b (p i).queries)] at tri
  linarith

theorem finite_observations {I : Type*} [Fintype I] (H : I → Type*) [∀i, NormedAddCommGroup (H i)]
    [∀i, InnerProductSpace ℂ (H i)] (p : ∀i, Experiment (H i)) (base : Oracle)
    (prior : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ a b : Oracle, Agrees prior a base ∧ Agrees prior b base ∧
      PaddedOracle.EqualClasses a ∧ ¬PaddedOracle.EqualClasses b ∧
      ∀ i, |reading (p i).reader (p i).observe a (p i).queries -
        reading (p i).reader (p i).observe b (p i).queries| < ε := by
  obtain ⟨a,b,left,right,collapse,hard,near⟩ := finite_states H p base prior ε pos
  exact ⟨a,b,left,right,collapse,hard,fun i =>
    (score_lipschitz (p i).observe (p i).contracts _ _ (normalized (p i).reader a _)
      (normalized (p i).reader b _)).trans_lt (near i)⟩

/-- A fixed finite-query experiment cannot recognize relative equality
with a positive uniform gap, even if probe addresses have infinite mean length. -/
theorem no_gap_test (p : Experiment K) (lo hi : ℝ) (gap : lo < hi) :
    ¬ ∀ a : Oracle, (PaddedOracle.EqualClasses a →
        hi ≤ reading p.reader p.observe a p.queries) ∧
      (¬PaddedOracle.EqualClasses a → reading p.reader p.observe a p.queries ≤ lo) := by
  intro test
  obtain ⟨a,b,_,_,collapse,hard,near⟩ := finite_observations
    (I := Unit) (fun _ => K) (fun _ => p) (fun _ => false) 0 (hi-lo) (sub_pos.mpr gap)
  have obs := (abs_lt.mp (near ())).2
  have high := (test a).1 collapse
  have low := (test b).2 hard
  linarith

end
end PhysicalPnp.OracleCoherentExperiment
