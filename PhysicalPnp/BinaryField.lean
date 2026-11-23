import PhysicalPnp.HotSampling
import PhysicalPnp.SpectralIsolation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! One deterministic on-site perturbation for every feasible family, with an
optimal bandwidth/resolution tradeoff and a quantitative cooling control. -/

namespace PhysicalPnp.BinaryField

open HotReadout Std.Sat

abbrev Assignment (d : ℕ) := Fin d → Bool

def rank {d : ℕ} (a : Assignment d) : ℕ := (HotSampling.bitIndex d a).val

theorem rank_onsite {d : ℕ} (a : Assignment d) :
    rank a = ∑ i : Fin d, if a i then 2^i.val else 0 := by
  change (finFunctionFinEquiv (fun i => finTwoEquiv.symm (a i))).val = _
  rw [finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases h : a i <;> simp [finTwoEquiv,h]

theorem rank_lt {d : ℕ} (a : Assignment d) : rank a < 2^d := (HotSampling.bitIndex d a).isLt

theorem rank_injective (d : ℕ) : Function.Injective (@rank d) :=
  fun _ _ h => (HotSampling.bitIndex d).injective (Fin.ext h)

theorem all_ranks {d i : ℕ} (hi : i<2^d) : ∃ a : Assignment d, rank a=i := by
  exact ⟨(HotSampling.bitIndex d).symm ⟨i,hi⟩, by simp [rank]⟩

/-- The surplus factor of two keeps all satisfying energies below one half in normalized units. -/
def scale (d : ℕ) := 2^(d+1)

def score {d : ℕ} (E : Assignment d → ℕ) (a : Assignment d) := E a * scale d + rank a

def energy {d : ℕ} (E : Assignment d → ℕ) (a : Assignment d) : ℚ := (score E a : ℚ)/scale d

private theorem scale_pos (d : ℕ) : 0<scale d := by unfold scale; positivity

theorem score_injective {d : ℕ} (E : Assignment d → ℕ) : Function.Injective (score E) := by
  intro a b same
  apply rank_injective d
  have bound (x : Assignment d) : rank x < scale d := by
    have := rank_lt x
    unfold scale; rw [pow_succ]; omega
  have h := congrArg (fun i => i%scale d) same
  simpa [score, Nat.add_mod, Nat.mod_eq_of_lt (bound a), Nat.mod_eq_of_lt (bound b)] using h

/-- Every nonempty formula domain has one ground state with a guaranteed positive gap. -/
theorem unique_ground {d : ℕ} (E : Assignment d → ℕ) (s : Finset (Assignment d)) (yes : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, b ≠ a → energy E a + 1/(scale d:ℚ) ≤ energy E b := by
  obtain ⟨a,ha,low⟩ := s.exists_min_image (score E) yes
  refine ⟨a,ha,fun b hb ne => ?_⟩
  have strict := lt_of_le_of_ne (low b hb) (fun eq => ne ((score_injective E eq).symm))
  unfold energy
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast strict

theorem decision_bands {d : ℕ} (E : Assignment d → ℕ) (a : Assignment d) :
    (E a = 0 → energy E a < 1/2) ∧ (E a ≠ 0 → 1 ≤ energy E a) := by
  have pos : (0:ℚ)<scale d := by exact_mod_cast scale_pos d
  constructor
  · intro zero
    apply (div_lt_div_iff₀ pos (by norm_num)).mpr
    simp only [score,zero,zero_mul,zero_add,one_mul]
    have := Nat.mul_lt_mul_of_pos_right (rank_lt a) (by decide : 0<2)
    simpa [scale,pow_succ] using (show (rank a:ℚ)*2 < (2^d*2 : ℕ) by exact_mod_cast this)
  · intro nonzero
    apply (le_div_iff₀ pos).mpr
    rw [one_mul]
    exact_mod_cast (show scale d ≤ score E a from
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero nonzero)).trans (Nat.le_add_right ..))

theorem verifier_threshold (V : Machine) (x : Word) (s t : ℕ) (total : Thermal.TotalAt V x s t) :
    let f := ParsimoniousCNF.verifierCNF V x s t
    Thermal.Accepts V x s t ↔ ∃ a, energy (violations f) a < 1/2 := by
  dsimp only
  let f := ParsimoniousCNF.verifierCNF V x s t
  rw [show Thermal.Accepts V x s t ↔ ∃ a, f.eval a = true from
    (ParsimoniousCNF.verifierCNF_sat_iff V x s t total).symm]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a,(decision_bands _ a).1 ((violations_zero f a).mpr h)⟩
  · rintro ⟨a, h⟩
    refine ⟨a,(violations_zero f a).mp ?_⟩
    by_contra pos
    have bad := (decision_bands _ a).2 pos
    linarith

/-- Every possible witness subset may be selected after the field is calibrated.
The lower bound holds for any real-valued field on all d bits with the indicated gap. -/
theorem necessary_range {d : ℕ} (e : Assignment d → ℝ) (base width gap : ℝ) (pos : 0<gap)
    (inside : ∀ x, base ≤ e x ∧ e x ≤ base+width)
    (resolves : ∀ s : Finset (Assignment d), s.Nonempty →
      ∃ x ∈ s, ∀ y ∈ s, y≠x → e x+gap ≤ e y) : 2^d ≤ 1+⌊width/gap⌋₊ := by
  have cap := SpectralIsolation.physical_capacity (t := 1) (fun _ => e) Finset.univ
    (fun _ => base) (fun _ => width) (fun _ => gap) (fun _ => pos) (fun _ x _ => inside x)
    (fun s _ hs => by
      obtain ⟨x,hx,h⟩ := resolves s hs
      exact ⟨0,x,hx,h⟩)
  simpa [Assignment,Fintype.card_fun] using cap

/-- An equilibrium giving the lowest level probability at least 2/3 must suppress
each individual excited state by a factor of at least two. -/
theorem two_levels {A : Type*} [Fintype A] (H : A → ℝ) (a b : A) (ne : a≠b) (β : ℝ)
    (success : 2/3 ≤ Real.exp (-β*H a) / (∑ x, Real.exp (-β*H x))) :
    Real.log 2 ≤ β*(H b-H a) := by
  classical
  haveI : Nonempty A := ⟨a⟩
  have pZ : 0<(∑ x, Real.exp (-β*H x)) :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  have pair : Real.exp (-β*H a) + Real.exp (-β*H b) ≤ ∑ x, Real.exp (-β*H x) := by
    simpa [ne] using Finset.sum_le_sum_of_subset_of_nonneg (s := ({a,b} : Finset A))
      (t := Finset.univ) (f := fun x => Real.exp (-β*H x)) (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
  have ratio := (le_div_iff₀ pZ).mp success
  have odds : 2 ≤ Real.exp (-β*H a) / Real.exp (-β*H b) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith only [ratio,pair])
  rw [← Real.exp_sub, show -β*H a- -β*H b=β*(H b-H a) by ring] at odds
  simpa using Real.log_le_log (by norm_num : (0:ℝ)<2) odds

/-- The first two ranks on a tautology differ by exactly one normalized grid unit. -/
theorem cooling_binary {d : ℕ} (hd : 0<d) (β : ℝ) :
    ∃ a : Assignment d, rank a = 0 ∧
      (2/3 ≤ Real.exp (-β*(energy (fun _ => 0) a:ℝ)) /
        (∑ x : Assignment d, Real.exp (-β*(energy (fun _ => 0) x:ℝ))) →
        (scale d : ℝ)*Real.log 2 ≤ β) := by
  have hD : 1 < 2^d := one_lt_pow₀ (by decide) hd.ne'
  obtain ⟨a,ha⟩ := all_ranks (show 0<2^d by omega)
  obtain ⟨b,hb⟩ := all_ranks hD
  refine ⟨a,ha,fun prob => ?_⟩
  have diff : a≠b := by intro eq; rw [eq,hb] at ha; omega
  have h := two_levels (fun x : Assignment d => (energy (fun _ => 0) x : ℝ)) a b diff β prob
  simp only [energy,score,zero_mul,zero_add,ha,hb,Nat.cast_one,Nat.cast_zero,zero_div,
    Rat.cast_zero,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,sub_zero,mul_one_div] at h
  have pos : (0:ℝ)<scale d := by exact_mod_cast scale_pos d
  simpa only [mul_comm] using (le_div_iff₀ pos).mp h

end PhysicalPnp.BinaryField
