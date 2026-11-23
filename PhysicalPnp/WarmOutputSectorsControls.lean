import PhysicalPnp.WarmOutputSectorsSelector
import PhysicalPnp.WarmEqualityChainSize
import PhysicalPnp.LastSymbolWarmPartition
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Two opposite-decision families with the same physical selector addresses.
The relative output signal decays exponentially in the original binary input
length, including the variable names in the equality-chain encoding. -/

namespace PhysicalPnp.WarmOutputSectors

open LocalReferenceSpin (Formula)
open IsingPatchNetwork (Patches)
open IsingPinnedFeasibility (patchId gauge selector)
open IsingTwoTrackVerifier (order)
open Filter Topology
set_option synthInstance.maxSize 2048

private theorem named_condition {N M : ℕ} (same : N=M) (g s : Fin N) (g' s' : Fin M)
    (hg : g.val=g'.val) (hs : s.val=s'.val) (b : Bool) (a : Patches N) :
    let test {j} (i k : Fin j) (x : Patches j) : ℚ :=
      if IsingGaugeGrid.flipBit (IsingSignedPatch.majority (x i)) (IsingSignedPatch.majority (x k))=b then 1 else 0
    test g s a = test g' s' (cast (congrArg Patches same) a) := by
  subst M
  simp [Fin.ext hg,Fin.ext hs]

theorem common_condition (F : Formula d) (G : Formula k) (same : order F=order G)
    (hg : (patchId F gauge).val=(patchId G gauge).val) (hs : (patchId F selector).val=(patchId G selector).val)
    (b : Bool) (a : Patches (order F)) :
    condition F b a = condition G b (cast (congrArg Patches same) a) :=
  named_condition same _ _ _ _ hg hs b a

theorem matched_gap (F : Formula d) (G : Formula k) (l : ℕ) (hf : l≤order F) (hg : l≤order G) :
    |outputRatio F / outputRatio G - 1| ≤ 15*(1/2:ℚ)^l :=
  (relative_of_bounds (matched F G l hf hg) (positive_output G)
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity : (0:ℚ)≤(1/2)^l)))).trans (radius_four l)

theorem chain_gap (n : ℕ) (b c : Bool) :
    |outputRatio (WarmEqualityChain.formula n b) / outputRatio (WarmEqualityChain.formula n c) - 1| ≤
      15*(1/2:ℚ)^((WarmEqualityChain.word n b).length) := by
  apply matched_gap
  · exact binary_length_le_order _
  · rw [WarmEqualityChain.word_lengths n b c]
    exact binary_length_le_order _

theorem chain_decision (n : ℕ) (b : Bool) :
    let F := WarmEqualityChain.formula n b
    (∃ x : IsingTwoTrackVerifier.State F,IsingPinnedFeasibility.relative F x selector=true ∧
      IsingTwoTrackVerifier.energy F x < IsingTwoTrackVerifier.energy F (IsingImprovement.reference F)) ↔ b=true := by
  dsimp only
  rw [improving_accept_iff,← Fintype.card_pos_iff,WarmEqualityChain.model_count]
  cases b <;> decide

theorem last_layout (n : ℕ) (b c : Bool) :
    let F := LastSymbolWarmPartition.F b n
    let G := LastSymbolWarmPartition.F c n
    order F=order G ∧ (patchId F gauge).val=(patchId G gauge).val ∧ (patchId F selector).val=(patchId G selector).val := by
  let V := LastSymbolControl.verifier
  let x := LastSymbolControl.input b n
  let y := LastSymbolControl.input c n
  have raw (t u : ℕ) (ht : t=u) :
      let F := ParsimoniousCNF.verifierCNF V x 0 t
      let G := ParsimoniousCNF.verifierCNF V y 0 u
      order F=order G ∧ (patchId F gauge).val=(patchId G gauge).val ∧ (patchId F selector).val=(patchId G selector).val := by
    subst u
    exact shape_layout (ParsimoniousCNF.verifierCNF V x 0 t) (ParsimoniousCNF.verifierCNF V y 0 t) rfl
      (FirstSymbolControl.verifier_shape V x y (by simp [x,y]) 0 t)
  exact raw (x.length+1) (y.length+1) (by simp [x,y])

theorem last_gap (n : ℕ) (b c : Bool) :
    |outputRatio (LastSymbolWarmPartition.F b n)/outputRatio (LastSymbolWarmPartition.F c n) - 1| ≤
      15*(1/2:ℚ)^(640*(n+1)^2) :=
  matched_gap _ _ _ (LastSymbolWarmPartition.size b n) (LastSymbolWarmPartition.size c n)

theorem hundred_bits :
    let F := LastSymbolWarmPartition.F true 99
    let G := LastSymbolWarmPartition.F false 99
    (Fintype.card (ParsimoniousCNF.Models F)=1 ∧ Fintype.card (ParsimoniousCNF.Models G)=0) ∧
      |outputRatio F/outputRatio G-1| ≤ 15*(1/2:ℚ)^6400000 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [LastSymbolWarmPartition.F,LastSymbolControl.models]
  · simp [LastSymbolWarmPartition.F,LastSymbolControl.models]
  · have eq := last_gap 99 true false
    rw [show 640*(99+1)^2=6400000 by decide] at eq
    exact eq

private theorem polynomial_decay (p : Polynomial ℕ) :
    Tendsto (fun n : ℕ => ((p.eval n:ℕ):ℝ)*(1/2:ℝ)^n) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | monomial k c =>
    have lim := (tendsto_pow_const_mul_const_pow_of_lt_one k (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (c:ℝ)
    simpa only [Polynomial.eval_monomial,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_zero] using lim
  | add p q hp hq => simpa only [Polynomial.eval_add,Nat.cast_add,add_mul,add_zero] using hp.add hq

/-- Above a polynomial-dependent length, every such pair has a relative
gap below reciprocal-polynomial accuracy whenever the denominator is positive. -/
theorem below_polynomial (p : Polynomial ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ {d k : ℕ} (F : Formula d) (G : Formula k), l≤order F → l≤order G →
      ((p.eval l:ℕ):ℚ)*|outputRatio F/outputRatio G-1| < 1 := by
  have shrink := (polynomial_decay p).const_mul (15:ℝ)
  have tail := (Filter.Tendsto.eventually_lt_const (by norm_num : (15:ℝ)*0<1) shrink)
  filter_upwards [tail] with l hl
  intro d k F G hf hg
  have eq : ((p.eval l:ℕ):ℚ)*(15*(1/2:ℚ)^l) < 1 := by
    apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    simpa only [mul_left_comm,mul_assoc,mul_comm] using hl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (matched_gap F G l hf hg) (Nat.cast_nonneg _)) eq

theorem chain_no_margin (p : Polynomial ℕ) :
    ∀ᶠ n : ℕ in atTop, ((p.eval (WarmEqualityChain.word n true).length:ℕ):ℚ) *
      |outputRatio (WarmEqualityChain.formula n true)/outputRatio (WarmEqualityChain.formula n false)-1| < 1 := by
  obtain ⟨l,tail⟩ := Filter.eventually_atTop.mp (below_polynomial p)
  refine Filter.eventually_atTop.mpr ⟨l,fun n hn => ?_⟩
  have grow := WarmEqualityChain.word_grows n true
  apply tail (WarmEqualityChain.word n true).length (by omega)
  · exact binary_length_le_order _
  · rw [WarmEqualityChain.word_lengths n true false]
    exact binary_length_le_order _

end PhysicalPnp.WarmOutputSectors
