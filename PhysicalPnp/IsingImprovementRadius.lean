import PhysicalPnp.IsingImprovement
import PhysicalPnp.FirstSymbolControl

/-! A Hamming-radius obstruction for improving the known inactive physical
configuration. The relevant boundary belongs to one of the two logical
vertices incident to the extra selector. -/

namespace PhysicalPnp.IsingImprovementRadius

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State order source)
open IsingImprovement (reference inactive weight decodeGauge)
open IsingPatchLayout (Spin Side)
open IsingPatchNetwork (width)

private theorem total_error (x : IsingConsensus.Patch k) :
    IsingConsensus.error x true+IsingConsensus.error x false=k+1 := by
  have one (b : Bool) : HotChain.mismatch b true+HotChain.mismatch b false=1 := by cases b <;> decide
  simp [IsingConsensus.error,← Finset.sum_add_distrib,one]

/-- A patch has 4N+1 boundary votes, so its majority can be changed from
a flat sign exactly when at least 2N+1 of those votes disagree with it. -/
theorem majority_iff (N : ℕ) (x : IsingConsensus.Patch (width N)) (b : Bool) :
    IsingSignedPatch.majority x≠b ↔ 2*N+1≤IsingConsensus.error x b := by
  have both := total_error x
  unfold width at both
  cases b <;> by_cases pick : IsingConsensus.error x true<IsingConsensus.error x false <;>
    simp [IsingSignedPatch.majority,pick] <;> omega

def halfRows (N : ℕ) : Finset (Side N) :=
  Finset.univ.map (Fin.castLEEmb (show 2*N+1≤width N+1 by unfold width; omega))

private theorem half_card (N : ℕ) : (halfRows N).card=2*N+1 := by
  rw [halfRows,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- Flip just the first 2N+1 boundary votes of an otherwise flat patch. -/
def examplePatch (N : ℕ) (b : Bool) : IsingConsensus.Patch (width N) := fun r c =>
  if c=0 ∧ r∈halfRows N then !b else b

theorem sharp_patch (N : ℕ) (b : Bool) :
    IsingConsensus.error (examplePatch N b) b=2*N+1 ∧ IsingSignedPatch.majority (examplePatch N b)≠b := by
  have score (r : Side N) : HotChain.mismatch (examplePatch N b r 0) b=if r∈halfRows N then 1 else 0 := by
    by_cases picked : r∈halfRows N <;> cases b <;> simp [examplePatch,HotChain.mismatch,picked]
  have count : IsingConsensus.error (examplePatch N b) b=2*N+1 := by
    simp only [IsingConsensus.error,score]
    rw [← Finset.sum_filter]
    have selected : Finset.univ.filter (fun i : Side N => i∈halfRows N)=halfRows N := by ext i; simp
    simp [selected,half_card]
  exact ⟨count,(majority_iff N _ b).mpr count.ge⟩

def boundary (i : Fin N) (r : Side N) : Spin N := .inl (i,r,0)
def count (mask : IsingPatchLayout.State N) := (Finset.univ.filter (fun u => mask u=true)).card
def onBoundary (mask : IsingPatchLayout.State N) (i : Fin N) :=
  (Finset.univ.filter (fun r => mask (boundary i r)=true)).card

theorem boundary_le (mask : IsingPatchLayout.State N) (i : Fin N) : onBoundary mask i≤count mask := by
  let emb : Side N ↪ Spin N := ⟨boundary i,fun a b h => congrArg (fun v : IsingPatchLayout.Store N => v.2.1) (Sum.inl.inj h)⟩
  let picked := Finset.univ.filter (fun r : Side N => mask (boundary i r)=true)
  have subset : picked.map emb⊆Finset.univ.filter (fun u => mask u=true) := by
    intro u hu
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hr).2⟩
  simpa only [count,onBoundary,Finset.card_map,picked] using Finset.card_le_card subset

def originalPatch (F : Formula d) (v : IsingGaugeGrid.Vertex F) : Fin (order F) :=
  IsingListPatch.original (IsingSelectorRecords.m F) (IsingSelectorRecords.vertex F v)

def patch (s : IsingPatchLayout.State N) (i : Fin N) : IsingConsensus.Patch (width N) := fun r c => s (.inl (i,r,c))

theorem reference_at (F : Formula d) (v : IsingGaugeGrid.Vertex F) (r c : Side (order F)) :
    reference F (.inl (originalPatch F v,r,c))=(inactive F).val v :=
  (IsingListPatch.lift_original (source F) ((inactive F).val ∘ (IsingSelectorRecords.vertex F).symm)
    (IsingSelectorRecords.vertex F v) r c).trans (congrArg (inactive F).val ((IsingSelectorRecords.vertex F).symm_apply_apply v))

theorem boundary_error (F : Formula d) (mask : State F) (v : IsingGaugeGrid.Vertex F) :
    IsingConsensus.error (patch (SignedCut.flip (reference F) mask) (originalPatch F v)) ((inactive F).val v)=
      onBoundary mask (originalPatch F v) := by
  have score (a b : Bool) : HotChain.mismatch (a ^^ b) a=if b then 1 else 0 := by cases a <;> cases b <;> rfl
  simp only [IsingConsensus.error,patch,SignedCut.flip,reference_at,score,onBoundary,boundary,Finset.card_filter]

set_option maxHeartbeats 1600000 in
theorem bit_changed (F : Formula d) (mask : State F) (v : IsingGaugeGrid.Vertex F) :
    decodeGauge F (SignedCut.flip (reference F) mask) v≠(inactive F).val v ↔
      2*order F+1≤onBoundary mask (originalPatch F v) := by
  have iff := majority_iff (order F) (patch (SignedCut.flip (reference F) mask) (originalPatch F v)) ((inactive F).val v)
  rw [boundary_error F mask v] at iff
  exact iff

def selectorVertex (F : Formula d) (gauge : Bool) : IsingGaugeGrid.Vertex F :=
  if gauge then .inr (IsingGaugeGrid.referenceSite F) else .inl (IsingGrid.readBit F)

private theorem bits_differ (a b : Bool→Bool) (h : IsingGaugeGrid.flipBit (a true) (a false)≠IsingGaugeGrid.flipBit (b true) (b false)) :
    ∃ side,a side≠b side := by
  by_contra! same
  exact h (by rw [same,same])

set_option maxHeartbeats 1600000 in
private theorem selected (F : Formula d) (mask : State F) (better : weight F mask<0) :
    ∃ side : Bool,decodeGauge F (SignedCut.flip (reference F) mask) (selectorVertex F side)≠(inactive F).val (selectorVertex F side) := by
  let active := decodeGauge F (SignedCut.flip (reference F) mask)
  have yes := ((IsingGaugeDecision.at_floor F active).mp (IsingImprovement.decoder_floor F (SignedCut.flip (reference F) mask) ((IsingImprovement.cut_improves F mask).mp better))).2
  have no := (inactive F).property.2.1
  change IsingGaugeGrid.flipBit (active (selectorVertex F true)) (active (selectorVertex F false))=true at yes
  change IsingGaugeGrid.flipBit ((inactive F).val (selectorVertex F true)) ((inactive F).val (selectorVertex F false))=false at no
  exact bits_differ (fun b => active (selectorVertex F b)) (fun b => (inactive F).val (selectorVertex F b))
    (fun eq => Bool.noConfusion ((yes.symm.trans eq).trans no))

/-- Some one of the two predetermined selector patches contains 2N+1
flipped boundary spins. The bound counts physical spin coordinates. -/
theorem selector_boundary (F : Formula d) (mask : State F) (better : weight F mask<0) :
    ∃ side : Bool,2*order F+1≤onBoundary mask (originalPatch F (selectorVertex F side)) := by
  obtain ⟨side,changed⟩ := selected F mask better
  exact ⟨side,(bit_changed F mask _).mp changed⟩

theorem negative_radius (F : Formula d) (mask : State F) (better : weight F mask<0) : 2*order F+1≤count mask := by
  obtain ⟨side,many⟩ := selector_boundary F mask better
  exact many.trans (boundary_le mask _)

theorem stable_ball (F : Formula d) (mask : State F) (small : count mask≤2*order F) : 0≤weight F mask := by
  by_contra! better
  have bad := negative_radius F mask better
  omega

theorem both_sides (F : Formula d) (mask : State F) (better : weight F mask<0) :
    2*order F+1≤min (count mask) (count (fun i => !mask i)) := by
  apply le_min (negative_radius F mask better) (negative_radius F _ ?_)
  exact (SignedCut.complement_weight (IsingImprovement.graph F) (reference F) mask).trans_lt better

theorem arity_order (F : Formula d) : 2*d≤order F := by
  have row : 2*d≤PlanarVerifierReadout.rows F := by rw [PlanarVerifierReadout.rows,LocalReferenceSpin.spin_count]; omega
  have nodes : PlanarVerifierReadout.rows F≤IsingSelectorRecords.n F := by
    simp only [IsingSelectorRecords.n,IsingSyndromeVerifier.spinCount,Nat.mul_succ]
    omega
  change 2*d≤IsingSelectorRecords.n F+2*IsingSelectorRecords.m F
  omega

theorem witness_order (V : Machine) (x : Word) (w t : ℕ) : 4*w≤order (ParsimoniousCNF.verifierCNF V x w t) := by
  have h := arity_order (ParsimoniousCNF.verifierCNF V x w t)
  change 2*(HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1))≤_ at h
  unfold HistoryCNF.variableCount at h
  omega

def yesCertificate (k : ℕ) : Thermal.AcceptingCertificates FirstSymbolControl.verifier (FirstSymbolControl.input true k) (k+1) 1 :=
  ⟨Thermal.encodeWord [] (by simp),by rw [Thermal.word_encode,FirstSymbolControl.one_step]; rfl⟩

def controlMask (k : ℕ) : State (FirstSymbolControl.formula true k) :=
  IsingImprovement.cutOfCertificate _ _ _ _ (FirstSymbolControl.total _ _) (yesCertificate k)

/-- The machine accepts in one transition. Its explicit optimal cut has
weight −2 and requires at least 8(k+1)+1 flips on this generated instance. -/
theorem one_step_control (k : ℕ) : weight (FirstSymbolControl.formula true k) (controlMask k)= -2 ∧
    8*(k+1)+1≤count (controlMask k) ∧
    (∀ mask : State (FirstSymbolControl.formula true k),weight (FirstSymbolControl.formula true k) (controlMask k)≤weight (FirstSymbolControl.formula true k) mask) := by
  have exactCost : weight (FirstSymbolControl.formula true k) (controlMask k)= -2 := IsingImprovement.certificate_weight _ _ _ _ _ _
  have radius := negative_radius _ (controlMask k) (by rw [exactCost]; decide)
  have lower := witness_order FirstSymbolControl.verifier (FirstSymbolControl.input true k) (k+1) 1
  change 4*(k+1)≤order (FirstSymbolControl.formula true k) at lower
  refine ⟨exactCost,by omega,fun s => ?_⟩
  rw [exactCost]
  exact IsingImprovement.weight_lower _ s

end PhysicalPnp.IsingImprovementRadius
