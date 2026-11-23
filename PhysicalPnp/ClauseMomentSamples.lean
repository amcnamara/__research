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

private theorem always_bounded (n : ℕ) (x : Assignment n) : badCount n x≤n := by
  simpa [badCount] using (List.count_le_length (l:=List.ofFn x) (a:=false))

private theorem no_endpoint (positive : 0<n) (x : Assignment n) :
    ¬(violations (formula n false) x=0 ∨ violations (formula n false) x=n+1) := by
  have nozero : violations (formula n false) x≠0 := by
    intro z
    have hit := (EqualityChainCut.zero_violations ..).mp z
    rw [(ClauseMomentPrecision.decisions n positive).2 x] at hit
    contradiction
  have maxEnergy : violations (formula n false) x≤n := by
    rw [ClauseMomentPrecision.energy]
    by_cases same : x=flat n true
    · simp [same,ClauseMomentPrecision.flat_count]
      omega
    · simpa [same] using always_bounded n x
  exact fun h => h.elim nozero (fun z=>by omega)

private theorem endpoint_iff (positive : 0<n) (x : Assignment n) :
    (violations (formula n true) x=0 ∨ violations (formula n true) x=n+1) ↔ x∉quiet n := by
  by_cases q : x∈quiet n
  · obtain ⟨f,t⟩ := (mem_quiet n x).mp q
    have e : violations (formula n true) x=violations (formula n false) x := by
      simp [ClauseMomentPrecision.energy,f,t]
    simp [q,e,no_endpoint positive]
  · rw [iff_true_intro q,iff_true]
    by_cases f : x=flat n false
    · exact Or.inr (by simp [ClauseMomentPrecision.energy,f,ClauseMomentPrecision.flat_count])
    · have t : x=flat n true := by
        by_contra h
        exact q ((mem_quiet n x).mpr ⟨f,h⟩)
      exact Or.inl (by simp [ClauseMomentPrecision.energy,t,ClauseMomentPrecision.flat_count,different positive])

/-- Answer yes as soon as at least one sampled energy is 0 or n+1. -/
def endpoints (n K : ℕ) (u : Fin K→ℕ) : ℝ := if ∃i,u i=0 ∨ u i=n+1 then 1 else 0

theorem attained (positive : 0<n) (K : ℕ) :
    probability n true K (endpoints n K)=gap n K ∧ probability n false K (endpoints n K)=0 := by
  have y (xs : Fin K→Assignment n) : endpoints n K (transcript n true xs)=
      if xs∈shared n K then 0 else 1 := by
    have eq : (∃i,transcript n true xs i=0 ∨ transcript n true xs i=n+1) ↔ xs∉shared n K := by
      simp only [transcript,endpoint_iff positive,shared,Fintype.mem_piFinset,not_forall]
    by_cases h : xs∈shared n K <;> simp [endpoints,eq,h]
  have z (xs : Fin K→Assignment n) : endpoints n K (transcript n false xs)=0 := by
    have none : ¬∃ i,transcript n false xs i=0 ∨ transcript n false xs i=n+1 :=
      fun ⟨i,h⟩=>no_endpoint positive (xs i) h
    simp [endpoints,none]
  simp only [probability,y,z,Finset.sum_const_zero,zero_div,and_true]
  exact changed_mass positive K

theorem exact_variation (positive : 0<n) (K : ℕ) :
    IsGreatest {r : ℝ | ∃ test : Reader K,(∀ u,0≤test u ∧ test u≤1) ∧
      probability n true K test-probability n false K test=r} (gap n K) := by
  obtain ⟨yes,no⟩ := attained positive K
  refine ⟨⟨endpoints n K,?_,by rw [yes,no,sub_zero]⟩,?_⟩
  · intro u
    unfold endpoints
    split <;> norm_num
  · rintro r ⟨test,valid,rfl⟩
    exact (le_abs_self _).trans (observation_gap positive K test valid)

theorem hundred (K : ℕ) (test : Reader K) (valid : ∀ u,0≤test u ∧ test u≤1)
    (yes : 2/3≤probability 100 true K test) (no : probability 100 false K test≤1/3) :
    211275100038038233582783867563≤K := by
  have lower := shot_budget 100 K (by decide) test valid yes no
  norm_num at lower
  omega

end PhysicalPnp.ClauseMomentSamples
