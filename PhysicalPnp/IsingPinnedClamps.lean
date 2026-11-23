import PhysicalPnp.IsingPinnedFeasibility

/-! Pin ordinary spins on the existing boundary rows. Fixing a strict
majority makes the required readout independent of every other spin. -/
namespace PhysicalPnp.IsingPinnedClamps

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State energy order)
open IsingPinnedFeasibility (Port gauge selector variablePort vertex patchId address vote relative read Improves Matches)
open IsingImprovement (modelState reference)

private theorem counts (X : Fin (IsingPatchNetwork.width N+1)→Bool) :
    (Finset.univ.filter (fun i => X i=true)).card+(Finset.univ.filter (fun i => X i=false)).card=4*N+1 := by
  have one (b : Bool) : (if b=true then 1 else 0)+(if b=false then 1 else 0)=1 := by cases b <;> decide
  rw [Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib]
  simp_rw [one]
  simp [IsingPatchNetwork.width,Nat.mul_comm]

def row (N : ℕ) : Fin (2*N+1) ↪ IsingPatchLayout.Side N :=
  Fin.castLEEmb (by unfold IsingPatchNetwork.width; omega)

def Fix (F : Formula d) (s : State F) (p : Port d) (b : Bool) :=
  ∀k : Fin (2*order F+1),s (address F p (row (order F) k))=b

theorem forces_vote (F : Formula d) (s : State F) (p : Port d) (b : Bool) (fixed : Fix F s p b) :
    vote F s p=b := by
  let N := order F
  let X := fun r => s (address F p r)
  have inside : Finset.univ.map (row N)⊆Finset.univ.filter (fun r => X r=b) := by
    intro r hr
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fixed k⟩
  have num := Finset.card_le_card inside
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at num
  rw [IsingPinnedFeasibility.vote_count]
  change decide (2*N+1≤(Finset.univ.filter (fun r => X r=true)).card)=b
  cases b
  · let ones := (Finset.univ.filter (fun r => X r=true)).card
    let zeros := (Finset.univ.filter (fun r => X r=false)).card
    have total : ones+zeros=4*N+1 := @counts N X
    change 2*N+1≤zeros at num
    change decide (2*N+1≤ones)=false
    exact decide_eq_false (by omega)
  · exact decide_eq_true num

private theorem complement_votes (N : ℕ) (X : IsingPatchLayout.Side N → Bool) :
    decide (2*N+1≤(Finset.univ.filter (fun r => (!(X r))=true)).card)=
    !decide (2*N+1≤(Finset.univ.filter (fun r => X r=true)).card) := by
  simp only [Bool.not_eq_true']
  let ones := (Finset.univ.filter (fun r => X r=true)).card
  let zeros := (Finset.univ.filter (fun r => X r=false)).card
  have total : ones+zeros=4*N+1 := @counts N X
  change decide (2*N+1≤zeros)= !decide (2*N+1≤ones)
  by_cases yes : 2*N+1≤ones
  · simp [yes,show ¬2*N+1≤zeros by omega]
  · simp [yes,show 2*N+1≤zeros by omega]

theorem reverse_vote (F : Formula d) (s : State F) (p : Port d) : vote F (SpinFlip.flip s) p= !(vote F s p) := by
  simp only [IsingPinnedFeasibility.vote_count,SpinFlip.flip]
  exact complement_votes (order F) (fun r => s (address F p r))

theorem reverse_relative (F : Formula d) (s : State F) (p : Port d) : relative F (SpinFlip.flip s) p=relative F s p := by
  simp only [relative,reverse_vote]
  cases vote F s gauge <;> cases vote F s p <;> rfl

def Clamps (F : Formula d) (p : Fin d→Option Bool) (g : Bool) (s : State F) :=
  Fix F s gauge g ∧ Fix F s selector (!g) ∧ ∀i b,p i=some b → Fix F s (variablePort i) (IsingGaugeGrid.flipBit g b)

def Feasible (F : Formula d) (p : Fin d→Option Bool) (g : Bool) :=
  ∃ s : State F, Improves F s ∧ Clamps F p g s

theorem read_clamps (F : Formula d) (p : Fin d→Option Bool) (g : Bool) (s : State F) (h : Clamps F p g s) :
    relative F s selector=true ∧ Matches p (read F s) := by
  rcases h with ⟨gaugeFix,on,pinned⟩
  constructor
  · rw [relative,forces_vote F _ _ _ gaugeFix,forces_vote F _ _ _ on]
    cases g <;> rfl
  · intro i b specified
    rw [IsingPinnedFeasibility.read,relative,forces_vote F _ _ _ gaugeFix,forces_vote F _ _ _ (pinned i b specified)]
    cases g <;> cases b <;> rfl

private theorem packed_value (F : Formula d) (z : IsingGaugeGrid.State F) (p : Port d) (r : IsingPatchLayout.Side (order F)) :
    IsingImprovement.pack F z (address F p r)=z (vertex F p) := by
  let i := IsingSelectorRecords.vertex F (vertex F p)
  have eq := IsingListPatch.lift_original (IsingTwoTrackVerifier.source F) (z ∘ (IsingSelectorRecords.vertex F).symm) i r 0
  simpa only [i,Function.comp_apply,Equiv.symm_apply_apply,IsingImprovement.pack,address,patchId] using eq

private theorem model_flat (F : Formula d) (m : ParsimoniousCNF.Models F) (p : Port d) :
    Fix F (modelState F m) p (vote F (modelState F m) p) := by
  intro k
  simp only [vote,modelState,IsingImprovement.decode_pack,packed_value]

private theorem model_origin (F : Formula d) (m : ParsimoniousCNF.Models F) : vote F (modelState F m) gauge=false := by
  simp only [vote,modelState,IsingImprovement.decode_pack,IsingPinnedFeasibility.gauge,vertex]
  let a := IsingImprovement.active F m
  have same := ((IsingGaugeGrid.at_offset_iff F a.val).mp a.property.2.2).1 (IsingGaugeGrid.referenceSite F)
  exact same.symm.trans a.property.1

theorem clamp_model (F : Formula d) (p : Fin d→Option Bool) (m : ParsimoniousCNF.Models F) (matchBits : Matches p m.val) :
    Clamps F p false (modelState F m) := by
  let s := modelState F m
  have org : vote F s gauge=false := model_origin F m
  have raw (q : Port d) : relative F s q=vote F s q := by rw [relative,org]; rfl
  have on : vote F s selector=true := (raw selector).symm.trans (IsingPinnedFeasibility.active F _ (IsingImprovement.model_better F m))
  refine ⟨?_,?_,?_⟩
  · have flat := model_flat F m gauge
    rw [model_origin] at flat
    exact flat
  · have flat := model_flat F m selector
    change vote F (modelState F m) selector=true at on
    rw [on] at flat
    exact flat
  intro i b present
  have data := (raw (variablePort i)).symm.trans ((congrFun (IsingPinnedFeasibility.read_lift F m) i).trans (matchBits i b present))
  have flat := model_flat F m (variablePort i)
  change vote F (modelState F m) (variablePort i)=b at data
  rw [data] at flat
  exact flat

theorem reverse_energy (F : Formula d) (s : State F) : energy F (SpinFlip.flip s)=energy F s := by
  have edge (q a b : Bool) : IsingSignedPatch.edgeCost q (!a) (!b)=IsingSignedPatch.edgeCost q a b := by
    cases q <;> cases a <;> cases b <;> rfl
  exact Finset.sum_congr rfl (fun b _ => edge _ _ _)

theorem reverse_clamps (F : Formula d) (p : Fin d→Option Bool) (g : Bool) (s : State F) (h : Clamps F p g s) :
    Clamps F p (!g) (SpinFlip.flip s) := by
  rcases h with ⟨anchor,onward,vars⟩
  refine ⟨fun k => congrArg Bool.not (anchor k),fun k => congrArg Bool.not (onward k),?_⟩
  intro i b pinned k
  have eq := congrArg Bool.not (vars i b pinned k)
  cases g <;> cases b <;> exact eq

/-- Fixing either global polarity realizes exactly the requested models
using the existing couplers. Each matching valuation has a ground-state lift. -/
theorem feasible_iff (F : Formula d) (p : Fin d→Option Bool) (g : Bool) :
    Feasible F p g ↔ ∃ a : ParsimoniousCNF.Models F,Matches p a.val := by
  constructor
  · rintro ⟨s,h,pins⟩
    exact (IsingPinnedFeasibility.feasible_iff F p).mp ⟨s,h,read_clamps F p g s pins⟩
  · rintro ⟨m,h⟩
    have clamps := clamp_model F p m h
    have ok := IsingImprovement.model_better F m
    cases g
    · exact ⟨modelState F m,ok,clamps⟩
    · exact ⟨SpinFlip.flip (modelState F m),by unfold Improves; rwa [reverse_energy],reverse_clamps F p false _ clamps⟩

private theorem vertex_inj (F : Formula d) : Function.Injective (vertex F) := by
  rintro (g|i) (h|j) same
  · cases g <;> cases h <;> simp_all [vertex]
  · cases g <;> simp [vertex,IsingGrid.readBit,PlanarVerifierReadout.refRow,LocalReferenceSpin.reference,
      LocalReferenceSpin.sw,LocalReferenceSpin.wire] at same
  · cases h <;> simp [vertex,IsingGrid.readBit,PlanarVerifierReadout.refRow,LocalReferenceSpin.reference,
      LocalReferenceSpin.sw,LocalReferenceSpin.wire] at same
  · simp only [vertex,Sum.inl.injEq,PlanarSpinGrid.Bit.horizontal.injEq,Equiv.apply_eq_iff_eq,true_and,and_true,
      LocalReferenceSpin.wire,Sum.inr.injEq] at same
    exact congrArg Sum.inr (congrArg Sigma.fst same)

theorem address_inj (F : Formula d) : Function.Injective (fun q : Port d × IsingPatchLayout.Side (order F) => address F q.1 q.2) := by
  rintro ⟨p,r⟩ ⟨q,s⟩ same
  have pair : (patchId F p,r,(0:IsingPatchLayout.Side (order F)))=(patchId F q,s,0) := Sum.inl.inj same
  have heads : (patchId F p).val=(patchId F q).val := congrArg (fun t : IsingPatchLayout.Store (order F) => t.1.val) pair
  have labels : IsingSelectorRecords.vertex F (vertex F p)=IsingSelectorRecords.vertex F (vertex F q) := Fin.ext heads
  exact Prod.ext (vertex_inj F ((IsingSelectorRecords.vertex F).injective labels))
    (congrArg (fun t => t.2.1) pair)

def specified (p : Fin d→Option Bool) := Finset.univ.filter (fun i => (p i).isSome=true)
abbrev Requested (p : Fin d→Option Bool) := Bool ⊕ {i // i∈specified p}
def channel (p : Fin d→Option Bool) : Requested p → Port d := Sum.map id Subtype.val

/-- List each physical spin only once, including the common gauge and selector. -/
def panel (F : Formula d) (p : Fin d→Option Bool) (rows : Fin k ↪ IsingPatchLayout.Side (order F)) :=
  Finset.univ.image (fun q : Requested p × Fin k => address F (channel p q.1) (rows q.2))

theorem panel_count (F : Formula d) (p : Fin d→Option Bool) (rows : Fin k ↪ IsingPatchLayout.Side (order F)) :
    (panel F p rows).card=((specified p).card+2)*k := by
  have inj : Function.Injective (channel p) := Function.injective_id.sumMap Subtype.val_injective
  have distinct : Function.Injective (fun q : Requested p × Fin k => address F (channel p q.1) (rows q.2)) := by
    intro a b same
    have eq := address_inj F (a₁:=(channel p a.1,rows a.2)) (a₂:=(channel p b.1,rows b.2)) same
    exact Prod.ext (inj (congrArg Prod.fst eq)) (rows.injective (congrArg Prod.snd eq))
  rw [panel,Finset.card_image_of_injective _ distinct,Finset.card_univ]
  simp [Requested,Nat.add_comm]

theorem resources (F : Formula d) (p : Fin d→Option Bool) :
    (panel F p (Function.Embedding.refl _)).card=((specified p).card+2)*(4*order F+1) ∧
    (panel F p (row (order F))).card=((specified p).card+2)*(2*order F+1) := by
  constructor
  · simpa only [IsingPatchNetwork.width,Nat.mul_comm] using panel_count F p (Function.Embedding.refl _)
  · exact panel_count F p _

end PhysicalPnp.IsingPinnedClamps
