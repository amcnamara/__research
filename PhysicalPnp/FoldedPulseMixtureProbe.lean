import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import PhysicalPnp.FoldedPulse
import PhysicalPnp.FoldedSATProbeFiles
import PhysicalPnp.UniqueProbeTranscriptCore

/-! A query selects a probability measure on the spatial interval and reads
the expected pulse height to closed absolute error. One instrument works on
every matched raw file, through these scalar replies alone. -/

namespace PhysicalPnp.FoldedSAT.Pulse.MixtureProbe

open MeasureTheory
open RobustRibbon (Interval)
open ProbeFiles (Signs word)
open UniqueProbeTranscript (Tree)

noncomputable section

abbrev Query := ProbabilityMeasure Interval
abbrev Reader := Tree Query ℝ

def field (w : Word) (x : Interval) : ℝ := value (RobustWitness.load w).source x.val

def mean (w : Word) (μ : Query) : ℝ := ∫ x,field w x ∂(μ : Measure Interval)

def Within (ε : ℝ) (w : Word) (read : Query → ℝ) : Prop :=
  ∀ μ, |read μ-mean w μ| ≤ ε

def Correct (n : ℕ) (ε : ℝ) (T : Reader) : Prop :=
  ∀ (s : Signs (n+1)) (b : Bool) (read : Query → ℝ), Within ε (word s b) read → T.run read=b

theorem field_word (s : Signs (n+1)) (b : Bool) (x : Interval) :
    field (word s b) x=value (ProbeFiles.formula s b) x.val :=
  congrArg (fun B : RobustWitness.Board => value B.source x.val) (ProbeFiles.board s b)

theorem field_pack (s t : Signs (n+1)) (b : Bool) (u : Interval) :
    field (word s b) (pack (n+1) t u) = if t=s ∧ b=true then height u.val else 0 := by
  rw [field_word,on_pack]
  simp only [ProbeFiles.eval_iff]

theorem field_no (s : Signs (n+1)) (x : Interval) : field (word s false) x = 0 := by
  rcases packed_or_endpoint (n+1) x with ⟨t,u,rfl⟩ | endpoint
  · simp [field_pack]
  · exact (field_word ..).trans (at_endpoint _ endpoint)

theorem sum_field (n : ℕ) (x : Interval) :
    (∑ s : Signs (n+1),field (word s true) x) ≤ 1 := by
  classical
  rcases packed_or_endpoint (n+1) x with ⟨t,u,rfl⟩ | endpoint
  · simpa only [field_pack,and_true,Finset.sum_ite_eq,Finset.mem_univ,if_true] using (height_bounds u.val).2
  · have off (s : Signs (n+1)) : field (word s true) x=0 := (field_word ..).trans (at_endpoint _ endpoint)
    simp [off]

theorem field_continuous (w : Word) : Continuous (field w) :=
  (continuous_value _).comp continuous_subtype_val

theorem field_integrable (w : Word) (μ : Query) : Integrable (field w) (μ : Measure Interval) :=
  (field_continuous w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_nonneg (w : Word) (μ : Query) : 0 ≤ mean w μ :=
  integral_nonneg (fun x => (bounds _ x.val).1)

theorem mean_no (s : Signs (n+1)) (μ : Query) : mean (word s false) μ = 0 := by
  simp [mean,field_no]

theorem sum_mean (n : ℕ) (μ : Query) : (∑ s : Signs (n+1),mean (word s true) μ) ≤ 1 := by
  let m := (μ : Measure Interval)
  have integrable := fun s (_ : s ∈ (Finset.univ : Finset (Signs (n+1)))) => field_integrable (word s true) μ
  calc
    _ = ∫ x, ∑ s : Signs (n+1),field (word s true) x ∂m := (integral_finset_sum _ integrable).symm
    _ ≤ ∫ _,(1:ℝ) ∂m := integral_mono (integrable_finset_sum _ integrable) (integrable_const 1) (sum_field n)
    _ = 1 := by simp [m]

/-- A response can be distinguishable from the common reading ε only
when its true mean exceeds 2ε strictly. -/
def detected (n : ℕ) (ε : ℝ) (μ : Query) : Finset (Signs (n+1)) :=
  Finset.univ.filter (fun s => 2*ε < mean (word s true) μ)

theorem detected_card (n b : ℕ) (ε : ℝ) (nonnegative : 0 ≤ ε)
    (budget : 1 ≤ 2*ε*((b:ℝ)+1)) (μ : Query) : (detected n ε μ).card ≤ b := by
  classical
  let D := detected n ε μ
  by_contra! more
  have big : b+1 ≤ D.card := more
  have nonempty : D.Nonempty := Finset.card_pos.mp (by omega)
  have jump := Finset.sum_lt_sum_of_nonempty nonempty (fun s hs => (Finset.mem_filter.mp hs).2)
  have subtotal : (∑ s ∈ D,mean (word s true) μ) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun s _ _ => mean_nonneg (word s true) μ)).trans (sum_mean n μ)
  have low : (b:ℝ)+1 ≤ D.card := by exact_mod_cast big
  have cap : 1 ≤ D.card*(2*ε) := budget.trans (by nlinarith [mul_le_mul_of_nonneg_right low (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) nonnegative)])
  have strict : ↑D.card*(2*ε) < ∑ s ∈ D,mean (word s true) μ := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using jump
  linarith

def maskedReply (s : Signs (n+1)) (ε : ℝ) (μ : Query) : ℝ :=
  if 2*ε < mean (word s true) μ then mean (word s true) μ else ε

theorem masked_within (s : Signs (n+1)) (ε : ℝ) (nonnegative : 0 ≤ ε) :
    Within ε (word s true) (maskedReply s ε) := by
  intro μ
  unfold maskedReply
  split
  · simpa only [sub_self,abs_zero] using nonnegative
  · exact abs_le.mpr ⟨by linarith,by linarith [mean_nonneg (word s true) μ]⟩

/-- The lower bound is on an actual admissible run for every unsatisfiable
matched file. Measures can be atomic, singular or concentrated arbitrarily. -/
theorem decision_lower (n b : ℕ) (ε : ℝ) (nonnegative : 0 ≤ ε)
    (budget : 1 ≤ 2*ε*((b:ℝ)+1)) (T : Reader) (correct : Correct n ε T) :
    2^(n+1) ≤ b*T.cost (fun _ => ε) := by
  classical
  let base : Query → ℝ := fun _ => ε
  let hidden := fun s : Signs (n+1) => maskedReply s ε
  have no := correct (fun _ => false) false base (fun μ => by simp [base,mean_no,abs_of_nonneg nonnegative])
  have yes (s : Signs (n+1)) := correct s true (hidden s) (masked_within s ε nonnegative)
  have same (s : Signs (n+1)) (μ : Query) (away : s ∉ detected n ε μ) : hidden s μ=base μ := by
    have h : ¬2*ε < mean (word s true) μ := fun hit => away (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)
    simp [hidden,maskedReply,base,h]
  have all := UniqueProbeTranscript.all_covered (detected n ε) base hidden same T no yes
  have count := T.coverage_bound (detected n ε) base b (detected_card n b ε nonnegative budget)
  simpa only [all,Finset.card_univ,Signs,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,base] using count

theorem half_impossible (n : ℕ) (ε : ℝ) (large : 1/2 ≤ ε) (T : Reader) : ¬Correct n ε T := by
  intro works
  have denied := decision_lower n 0 ε (by linarith) (by push_cast; linarith) T works
  simp at denied

end
end PhysicalPnp.FoldedSAT.Pulse.MixtureProbe
