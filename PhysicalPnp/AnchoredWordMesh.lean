import PhysicalPnp.AnchoredWordReach
import PhysicalPnp.RobustWitnessMesh

/-! Construct a decision-preserving one-dimensional mesh on the reachable
suffix states. Distinct assignments can arrive in the same cell. Doubling
the integer amplitudes gives a closed additive error allowance of one. -/
namespace PhysicalPnp.AnchoredWord

open Set

def flags (rules : List Ban) (n : ℕ) : Vector Bool (states rules).length :=
  let live := reachable rules n
  Vector.ofFn fun i => decide ((states rules).get i ∈ live)

theorem flag_at (rules : List Ban) (n : ℕ) (i : Fin (states rules).length) :
    (flags rules n).get i = true ↔ (states rules).get i ∈ reachable rules n := by
  simp [flags, Vector.get]

theorem flags_iff (rules : List Ban) (n : ℕ) :
    (∃ i, (flags rules n).get i = true) ↔ ∃ w : List Bool, w.length = n ∧ Valid rules w := by
  constructor
  · rintro ⟨i, hit⟩
    obtain ⟨w, len, valid, _⟩ := (mem_reachable ..).mp ((flag_at ..).mp hit)
    exact ⟨w, len, valid⟩
  · rintro ⟨w, len, valid⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (summary_spec rules w).1
    exact ⟨i, (flag_at ..).mpr (hi ▸ (mem_reachable ..).mpr ⟨w, len, valid, rfl⟩)⟩

def samples (rules : List Ban) (n : ℕ) : List ℤ :=
  (RobustWitness.Mesh.vertices (flags rules n).toList).map (2 * ·)

theorem sample_count (rules : List Ban) (n : ℕ) :
    (samples rules n).length = 2 * (1 + rules.length + (rules.map fun p => p.pattern.length).sum) + 1 := by
  simp [samples, RobustWitness.Mesh.vertices_length, state_count]

noncomputable def field (rules : List Ban) (n : ℕ) (x : ℝ) : ℝ :=
  2 * RobustWitness.Mesh.normalized (flags rules n) x

theorem robust_flags (a : Vector Bool m) (pos : 0 < m) (g : ℝ → ℝ) (cont : ContinuousOn g (Icc 0 1))
    (close : ∀ x ∈ Icc (0 : ℝ) 1, |g x - 2*RobustWitness.Mesh.normalized a x| ≤ 1) :
    (∃ x ∈ Icc (0 : ℝ) 1, g x = 0) ↔ ∃ i, a.get i = true := by
  have scaled (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |g x / 2 - RobustWitness.Mesh.normalized a x| < 1 := by
    have h := close x hx
    change |g x - 2 * RobustWitness.Mesh.normalized a x| ≤ 1 at h
    rw [show g x / 2 - RobustWitness.Mesh.normalized a x =
      (g x - 2 * RobustWitness.Mesh.normalized a x) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have eq := RobustWitness.Mesh.normalized_robust a pos (fun x => g x / 2) (cont.div_const 2) scaled
  simpa only [div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] using eq

theorem robust (rules : List Ban) (n : ℕ) (g : ℝ → ℝ) (cont : ContinuousOn g (Icc 0 1))
    (close : ∀ x ∈ Icc (0 : ℝ) 1, |g x - field rules n x| ≤ 1) :
    (∃ x ∈ Icc (0 : ℝ) 1, g x = 0) ↔ ∃ w : List Bool, w.length = n ∧ Valid rules w :=
  (robust_flags (flags rules n) (by simp [states]) g cont close).trans (flags_iff rules n)

end PhysicalPnp.AnchoredWord
