import PhysicalPnp.ClauseThermalHiddenTripleQuery
import PhysicalPnp.ClauseMomentPrecision
import PhysicalPnp.QuantumSiteAlgebraBits

/-! Under independent fair preparation, the unknown-triple files differ
by exactly one unit of unpinned energy variance. Every individual
padding block omits a host in the hidden parity. Flipping that host
pairs the cross terms with opposite signs in the full ensemble. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple.Fluctuation

open EqualityChainCut (violations)
open ClauseThermalPinTomography (parityFile energy_control)
open QuantumSiteAlgebra (flipWord flipEquiv)
open private relabel_energy from PhysicalPnp.SpectralRawFormula

abbrev Config (n : ℕ) := Fin (ClauseRegularPad.sites n) → Bool

private def signal (T : Triple n) (x : Config n) : ℚ :=
  if x (port T 0) ^^ x (port T 1) ^^ x (port T 2) then -1 else 1

private def background (n : ℕ) (x : Config n) : ℚ := 1 + violations (common n) x

private theorem split_energy (T : Triple n) (b : Bool) (x : Config n) :
    (violations (form T b) x : ℚ) = background n x + if b then signal T x else 0 := by
  rw [exposed]
  have eq : violations ((parityFile b).relabel (port T) ++ common n) x =
      violations (parityFile b) (x ∘ port T) + violations (common n) x := by
    have changeNames := relabel_energy (parityFile b) (port T) x
    simpa [violations,HotReadout.violations] using congrArg (· + violations (common n) x) changeNames
  rw [eq, Nat.cast_add, energy_control]
  cases b <;> cases h : (x (port T 0) ^^ x (port T 1) ^^ x (port T 2)) <;>
    simp [Function.comp_def, h, signal, background]
  all_goals ring

private theorem flips_signal (T : Triple n) (j : Fin 3) (x : Config n) :
    signal T (flipWord (port T j) x) = -signal T x := by
  have read (u : Fin 3) : flipWord (port T j) x (port T u) =
      if u = j then !(x (port T u)) else x (port T u) := by
    by_cases same : u=j
    · subst u; simp [flipWord]
    · simp [flipWord, Function.update_of_ne ((port T).injective.ne same), same]
  simp only [signal, read]
  fin_cases j <;> cases x (port T 0) <;> cases x (port T 1) <;> cases x (port T 2) <;> decide

private theorem cancelled (T : Triple n) (j : Fin 3) (f : Config n → ℚ)
    (invariant : ∀ x, f (flipWord (port T j) x) = f x) :
    (∑ x, signal T x * f x) = 0 := by
  have turn := (flipEquiv (port T j)).sum_comp (fun x => signal T x * f x)
  change (∑ x, signal T (flipWord (port T j) x) * f (flipWord (port T j) x)) = _ at turn
  simp only [flips_signal, invariant, neg_mul, Finset.sum_neg_distrib] at turn
  linarith

private theorem background_cross (T : Triple n) : (∑ x, signal T x * background n x) = 0 := by
  have zero : (∑ x, signal T x * (1:ℚ)) = 0 := cancelled T 0 (fun _ => 1) (fun _ => rfl)
  have block (i : Fin n) : (∑ x, signal T x * (violations (ClauseRegularPad.mounted i) x : ℚ)) = 0 := by
    obtain ⟨j, different⟩ : ∃ j : Fin 3, host T j ≠ i := by
      by_cases same : host T 0 = i
      · exact ⟨1, fun eq => (by decide : (1:Fin 3) ≠ 0) ((host T).injective (eq.trans same.symm))⟩
      · exact ⟨0,same⟩
    apply cancelled T j
    intro x
    have unchanged : flipWord (port T j) x ∘ ClauseRegularPad.mount i = x ∘ ClauseRegularPad.mount i := by
      funext a
      have apart : ClauseRegularPad.mount i a ≠ port T j := fun eq =>
        different ((ClauseRegularPad.mount_eq i (host T j) a 0).mp eq).1.symm
      exact Function.update_of_ne apart _ _
    have rename (y : Config n) : violations (ClauseRegularPad.mounted i) y =
        violations ClauseRegularPad.block (y ∘ ClauseRegularPad.mount i) :=
      relabel_energy ClauseRegularPad.block (ClauseRegularPad.mount i) y
    rw [rename, rename, unchanged]
  have sumBlocks (xs : List (Fin n)) :
      (∑ x, signal T x * (violations (xs.flatMap ClauseRegularPad.mounted) x : ℚ)) = 0 := by
    induction xs with
    | nil => simp [violations]
    | cons i rest ih =>
      have add (x : Config n) : violations ((i::rest).flatMap ClauseRegularPad.mounted) x =
          violations (ClauseRegularPad.mounted i) x + violations (rest.flatMap ClauseRegularPad.mounted) x := by
        simp [violations]
      simp only [add, Nat.cast_add, mul_add, Finset.sum_add_distrib, block, ih, add_zero]
  simp only [background, mul_add, Finset.sum_add_distrib, zero, zero_add]
  exact sumBlocks _

def baselineMoment (n order : ℕ) : ℚ :=
  (∑ x, (background n x)^order) / (2:ℚ)^(ClauseRegularPad.sites n)

def moment (T : Triple n) (b : Bool) (order : ℕ) : ℚ :=
  ClauseMomentPrecision.mean (form T b) (fun v => (v:ℚ)^order)

theorem negative (T : Triple n) (order : ℕ) : moment T false order = baselineMoment n order := by
  simp [moment, ClauseMomentPrecision.mean, ClauseMomentPrecision.total, split_energy, baselineMoment]

theorem first (T : Triple n) (b : Bool) : moment T b 1 = baselineMoment n 1 := by
  cases b
  · exact negative T _
  · have avg := cancelled T 0 (fun _ => 1) (fun _ => rfl)
    simp only [mul_one] at avg
    simp [moment, ClauseMomentPrecision.mean, ClauseMomentPrecision.total, split_energy,
      baselineMoment, Finset.sum_add_distrib, avg]

theorem second (T : Triple n) (b : Bool) :
    moment T b 2 = baselineMoment n 2 + if b then 1 else 0 := by
  cases b
  · simpa using negative T 2
  · have sq (x : Config n) : (signal T x)^2 = 1 := by unfold signal; split <;> norm_num
    have expand (x : Config n) : ((violations (form T true) x : ℚ))^2 =
        (background n x)^2 + 2*(signal T x*background n x) + 1 := by
      rw [split_energy]
      simp only [if_true]
      nlinarith only [sq x]
    simp only [moment, ClauseMomentPrecision.mean, ClauseMomentPrecision.total, expand, baselineMoment,
      Finset.sum_add_distrib, ←Finset.mul_sum, background_cross, mul_zero, add_zero, if_true]
    simp [Config, Fintype.card_fun, add_div]

theorem variance (T : Triple n) (b : Bool) :
    moment T b 2 - (moment T b 1)^2 =
      (baselineMoment n 2 - (baselineMoment n 1)^2) + if b then 1 else 0 := by
  rw [second,first]
  ring

theorem decision (T : Triple n) (b : Bool) (report : ℚ) (accurate : |report - moment T b 2| < 1/2) :
    decide (baselineMoment n 2 + 1/2 ≤ report) = HistoryCNF.binarySATLanguage (uniformFile T b) := by
  rw [verdict]
  rw [second] at accurate
  obtain ⟨low, high⟩ := abs_lt.mp accurate
  cases b <;> simp_all only [Bool.false_eq_true, if_false, add_zero, if_true,
    decide_eq_false_iff_not, decide_eq_true_eq] <;> linarith

end PhysicalPnp.ClauseThermalHiddenTriple.Fluctuation
