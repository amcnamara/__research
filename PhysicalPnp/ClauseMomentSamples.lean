import PhysicalPnp.ClauseMomentPrecision

/-! Joint tests of the entire energy transcript on fresh independent uniform
assignments. A real-valued acceptance probability for each complete transcript
allows shared private randomness and arbitrary classical postprocessing. -/
namespace PhysicalPnp.ClauseMomentSamples

open ClauseMomentPrecision (formula flat mean)
open EqualityChainCut (violations)
open SpectralUnitLower (badCount)

abbrev Assignment (n : ℕ) := Fin n → Bool
abbrev Reader (K : ℕ) := (Fin K → ℕ) → ℝ

def transcript (n : ℕ) (sign : Bool) (xs : Fin K → Assignment n) (i : Fin K) :=
  violations (formula n sign) (xs i)

noncomputable def probability (n : ℕ) (sign : Bool) (K : ℕ) (test : Reader K) : ℝ :=
  (∑ xs : Fin K → Assignment n,test (transcript n sign xs))/((2:ℝ)^n)^K

def quiet (n : ℕ) : Finset (Assignment n) :=
  (Finset.univ.erase (flat n true)).erase (flat n false)

def shared (n K : ℕ) := Fintype.piFinset (fun _ : Fin K => quiet n)

private theorem different {n : ℕ} (positive : 0<n) : flat n true ≠ flat n false :=
  fun eq => Bool.noConfusion (congrFun eq ⟨0,positive⟩)

private theorem mem_quiet (n : ℕ) (x : Assignment n) :
    x∈quiet n ↔ x≠flat n false ∧ x≠flat n true := by simp [quiet]

private theorem same {xs : Fin K → Assignment n} (ok : xs∈shared n K) :
    transcript n true xs=transcript n false xs := by
  funext i
  obtain ⟨f,t⟩ := (mem_quiet ..).mp (Fintype.mem_piFinset.mp ok i)
  simp [transcript,ClauseMomentPrecision.energy,f,t]

private theorem quiet_card (positive : 0<n) : (quiet n).card+2=2^n := by
  have mem : flat n false∈(Finset.univ.erase (flat n true)) :=
    by simp [(different positive).symm]
  have t := Finset.card_erase_add_one (s:=Finset.univ) (Finset.mem_univ (flat n true))
  have f := Finset.card_erase_add_one mem
  have total : (Finset.univ : Finset (Assignment n)).card=2^n := by simp [Fintype.card_fun]
  unfold quiet
  omega

noncomputable def gap (n K : ℕ) : ℝ := 1-(1-2/(2:ℝ)^n)^K

private theorem changed_mass (positive : 0<n) (K : ℕ) :
    (∑ xs : Fin K → Assignment n, if xs∈shared n K then (0:ℝ) else 1)/((2:ℝ)^n)^K=gap n K := by
  let S := shared n K
  have quietSize : ((quiet n).card : ℝ)=(2:ℝ)^n-2 := by
    have z : ((quiet n).card : ℝ)+2=2^n := by exact_mod_cast quiet_card positive
    linarith
  have count : (∑ xs : Fin K → Assignment n, if xs∈S then (0:ℝ) else 1)=
      ((2:ℝ)^n)^K-((quiet n).card : ℝ)^K := by
    have flip (xs : Fin K→Assignment n) : (if xs∈S then (0:ℝ) else 1)=
        1-(if xs∈S then 1 else 0) := by split <;> norm_num
    simp only [flip,Finset.sum_sub_distrib]
    rw [show (∑ xs : Fin K→Assignment n,if xs∈S then (1:ℝ) else 0)=(S.card:ℝ) by simp [Finset.sum_ite]]
    simp [S,shared,Fintype.card_piFinset,Fintype.card_fun]
  change (∑ xs : Fin K→Assignment n, if xs∈S then (0:ℝ) else 1)/_ = _
  rw [count,quietSize,sub_div,div_self (by positivity),←div_pow,sub_div,div_self (by positivity),gap]

/-- Exact one-sample inequality directly from the signed rational histogram. -/
theorem one_shot (n : ℕ) (f : ℕ → ℚ) (valid : ∀ u, 0≤f u ∧ f u≤1) :
    |mean (formula n true) f - mean (formula n false) f| ≤ 2/(2:ℚ)^n := by
  rw [ClauseMomentPrecision.difference,abs_div,abs_of_pos (by positivity : (0:ℚ)<2^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨a,b⟩ := valid 0
  obtain ⟨c,d⟩ := valid 1
  obtain ⟨e,g⟩ := valid n
  obtain ⟨h,j⟩ := valid (n+1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Pair the two sample experiments using the same independent assignments.
Every observation agrees whenever all sampled assignments are nonconstant. -/
theorem observation_gap (positive : 0<n) (K : ℕ) (test : Reader K)
    (valid : ∀ u,0≤test u ∧ test u≤1) :
    |probability n true K test-probability n false K test|≤gap n K := by
  rw [probability,probability,←sub_div,←Finset.sum_sub_distrib,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<(2^n)^K),←changed_mass positive]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro xs _
  by_cases q : xs∈shared n K
  · simp [same q,q]
  · rw [if_neg q]
    obtain ⟨yl,yu⟩ := valid (transcript n true xs)
    obtain ⟨nl,nu⟩ := valid (transcript n false xs)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem bias_range (positive : 0<n) : 0≤2/(2:ℝ)^n ∧ 2/(2:ℝ)^n≤1 := by
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [pow_succ]
  have := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)
  linarith

theorem linear_gap (positive : 0<n) (K : ℕ) : gap n K ≤ (K:ℝ)*(2/(2:ℝ)^n) := by
  let p : ℝ := 2/2^n
  obtain ⟨lo,hi⟩ := bias_range positive
  change 0≤p at lo
  change p≤1 at hi
  change 1-(1-p)^K≤K*p
  induction K with
  | zero => simp
  | succ K ih =>
    have bound := pow_le_one₀ (sub_nonneg.mpr hi) (show 1-p≤1 by linarith) (n:=K)
    have product := mul_le_mul_of_nonneg_left bound lo
    rw [pow_succ,Nat.cast_succ]
    linarith

theorem shot_budget (n K : ℕ) (positive : 0<n) (test : Reader K)
    (valid : ∀ u,0≤test u ∧ test u≤1)
    (yes : 2/3≤probability n true K test) (no : probability n false K test≤1/3) :
    2^n≤6*K := by
  have h := (le_abs_self _).trans ((observation_gap positive K test valid).trans (linear_gap positive K))
  have rat : (1/3:ℝ)≤(K:ℝ)*(2/2^n) := by linarith
  rw [←mul_div_assoc] at rat
  have lhs := (le_div_iff₀ (by positivity : (0:ℝ)<2^n)).mp rat
  have : (2:ℝ)^n≤6*K := by linarith
  exact_mod_cast this

end PhysicalPnp.ClauseMomentSamples
