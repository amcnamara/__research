import PhysicalPnp.IsingImprovement
import PhysicalPnp.SignedCutCoverBudget

/-! Broken bonds at the supplied inactive state form a matching. Every
negative-capacity cover therefore needs a distinct vertex per broken bond. -/

namespace PhysicalPnp.IsingReferenceMatching

open IsingPatchNetwork (Cable)
open IsingPatchLayout (Spin Bond len ends)
open IsingTwoTrackVerifier (order source floor)
open LocalReferenceSpin (Formula)

set_option synthInstance.maxSize 512

def finalBond (e : Cable N) : Bond N := .inr (.inr ⟨e,Fin.last (len e)⟩)
def port (b : Bond N) (side : Bool) := if side then (ends b).2 else (ends b).1

private theorem interior_pos (e : Cable N) : 0<len e := by
  have a := IsingPatchLayout.depth_pos e
  have b := IsingPatchLayout.span_pos e
  have h := IsingPatchLayout.steps_eq e
  unfold IsingPatchLayout.steps at h
  omega

private def penultimate (e : Cable N) : Fin (len e) := ⟨len e-1,by have := interior_pos e; omega⟩

private theorem first_port (e : Cable N) : port (finalBond e) false=.inr ⟨e,penultimate e⟩ := by
  have eq := IsingPatchLayout.steps_eq e
  have pos := interior_pos e
  simp [port,finalBond,ends,IsingPatchLayout.station,show len e≠0 by omega,show len e≠IsingPatchLayout.steps e by omega,penultimate]

private theorem last_port (e : Cable N) : port (finalBond e) true=.inl (IsingPatchLayout.endpoint e true) := by
  have eq := IsingPatchLayout.steps_eq e
  simp [port,finalBond,ends,IsingPatchLayout.station,eq,show IsingPatchLayout.steps e≠0 by omega]

private theorem endpoint_injective (N : ℕ) : Function.Injective (fun e : Cable N => IsingPatchLayout.endpoint e true) := by
  intro e f same
  have right := congrArg Prod.fst same
  have rows := congrArg (fun v : IsingPatchLayout.Store N => v.2.1) same
  have both : (e.1.val.1,e.2)=(f.1.val.1,f.2) := finProdFinEquiv.injective (Fin.castSucc_inj.mp rows)
  obtain ⟨left,slot⟩ := Prod.mk.inj both
  exact Prod.ext (Subtype.ext (Prod.ext left right)) slot

theorem terminal_ports (N : ℕ) : Function.Injective (fun p : Cable N × Bool => port (finalBond p.1) p.2) := by
  rintro ⟨e,u⟩ ⟨f,v⟩ eq
  change port (finalBond e) u=port (finalBond f) v at eq
  cases u <;> cases v <;> simp only [first_port,last_port,Sum.inl.injEq,Sum.inr.injEq] at eq
  · exact Prod.ext (congrArg Sigma.fst eq) rfl
  · contradiction
  · contradiction
  · exact Prod.ext (endpoint_injective N eq) rfl

private theorem broken_last (neg : Cable N→Bool) (s : Fin N→Bool) (b : Bond N)
    (bad : IsingSignedPatch.bondCost neg (IsingSignedPatch.lift s) b≠0) : ∃ e,b=finalBond e := by
  let f q i j := IsingSignedPatch.edgeCost q (s i) (s j)
  have diag (i) : f false i i=0 := by simp [f,IsingSignedPatch.edgeCost,HotChain.mismatch]
  rcases b with ⟨i,r,c⟩|⟨i,r,c⟩|⟨e,j⟩
  · exact (bad (diag i)).elim
  · exact (bad (diag i)).elim
  · have last := IsingSignedPatch.last_bond neg f diag e j
    have hit : j=Fin.last (len e) := by
      by_contra early
      exact bad (last.trans (if_neg early))
    subst j
    exact ⟨e,rfl⟩

def broken (F : Formula d) : Finset (Bond (order F)) := Finset.univ.filter (fun b =>
  SignedCut.cost (IsingImprovement.graph F) (IsingImprovement.reference F) b≠0)

theorem mem_broken (F : Formula d) (b : Bond (order F)) : b∈broken F ↔
    SignedCut.polarity (IsingImprovement.graph F) (IsingImprovement.reference F) b= -1 := by
  simp only [broken,Finset.mem_filter,Finset.mem_univ,true_and,SignedCut.polarity]
  split <;> simp_all

theorem broken_count (F : Formula d) : (broken F).card=floor F+2 := by
  rw [← IsingImprovement.reference_energy,broken,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro b _
  have cap := IsingSignedPatch.unit_cost (IsingListPatch.cableSign (source F)) (IsingImprovement.reference F) b
  change SignedCut.cost (IsingImprovement.graph F) (IsingImprovement.reference F) b≤1 at cap
  change (if SignedCut.cost (IsingImprovement.graph F) (IsingImprovement.reference F) b≠0 then 1 else 0)=
    SignedCut.cost (IsingImprovement.graph F) (IsingImprovement.reference F) b
  split <;> omega

theorem only_final (F : Formula d) {b : Bond (order F)} (bad : b∈broken F) : ∃ e,b=finalBond e :=
  broken_last (IsingListPatch.cableSign (source F))
    (IsingListPatch.extend (source F) ((IsingImprovement.inactive F).val ∘ (IsingSelectorRecords.vertex F).symm)) b
    (Finset.mem_filter.mp bad).2

abbrev Broken (F : Formula d) := {b // b∈broken F}

/-- The 2k endpoints of the k broken bonds are all different. -/
theorem matching (F : Formula d) : Function.Injective (fun p : Broken F × Bool => port p.1.val p.2) := by
  rintro ⟨⟨b,bad⟩,i⟩ ⟨⟨c,bad'⟩,j⟩ same
  obtain ⟨e,rfl⟩ := only_final F bad
  obtain ⟨f,rfl⟩ := only_final F bad'
  have eq := terminal_ports (order F) (a₁:=(e,i)) (a₂:=(f,j)) same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

def Covers (F : Formula d) (C : Finset (Spin (order F))) := ∀ b∈broken F,(ends b).1∈C ∨ (ends b).2∈C
def leftCover (F : Formula d) := (broken F).image (fun b => (ends b).1)

theorem covers_left (F : Formula d) : Covers F (leftCover F) :=
  fun _ h => Or.inl (Finset.mem_image_of_mem _ h)

theorem cover_lower (F : Formula d) (C : Finset (Spin (order F))) (covers : Covers F C) : floor F+2≤C.card := by
  let side (b : Broken F) := decide ((ends b.val).1∉C)
  have present (b : Broken F) : port b.val (side b)∈C := by
    have h := covers b.val b.property
    by_cases left : (ends b.val).1∈C <;> simp_all [side,port]
  let pick (b : Broken F) : C := ⟨port b.val (side b),present b⟩
  have inj : Function.Injective pick := by
    intro b c eq
    exact congrArg Prod.fst (matching F (a₁:=(b,side b)) (a₂:=(c,side c)) (congrArg Subtype.val eq))
  simpa only [Fintype.card_coe,broken_count] using Fintype.card_le_of_injective pick inj

theorem left_count (F : Formula d) : (leftCover F).card=floor F+2 := by
  apply le_antisymm (Finset.card_image_le.trans (broken_count F).le)
  exact cover_lower F _ (covers_left F)

/-- The input to a cover-based algorithm uses the negative capacities of
the cut about the supplied state. A fixed pair of numberings may be used. -/
def numbered (F : Formula d) (vertices : Spin (order F) ≃ Fin n) (edges : Bond (order F) ≃ Fin m) : SignedCutFlow.Signed n m :=
  SignedCutFlow.relative (SignedCutCoverBudget.numbered (IsingImprovement.graph F) vertices edges)
    (IsingImprovement.reference F ∘ vertices.symm)

private theorem numbered_negative (F : Formula d) (vertices : Spin (order F) ≃ Fin n) (edges : Bond (order F) ≃ Fin m) (e : Fin m) :
    (numbered F vertices edges).negative e=decide (edges.symm e∈broken F) := by
  simp [numbered,SignedCutFlow.relative,SignedCutCoverBudget.numbered,broken,SignedCut.cost]

private theorem numbered_polarity (F : Formula d) (vertices : Spin (order F) ≃ Fin n) (edges : Bond (order F) ≃ Fin m) (e : Fin m) :
    SignedCut.polarity (numbered F vertices edges) (fun _ => false) e=
      SignedCut.polarity (IsingImprovement.graph F) (IsingImprovement.reference F) (edges.symm e) := by
  change (if IsingSignedPatch.edgeCost ((numbered F vertices edges).negative e) false false=0 then 1 else -1)=_
  rw [numbered_negative]
  by_cases bad : edges.symm e∈broken F
  · rw [(mem_broken F _).mp bad]
    simp [IsingSignedPatch.edgeCost,HotChain.mismatch,bad]
  · have zero : SignedCut.cost (IsingImprovement.graph F) (IsingImprovement.reference F) (edges.symm e)=0 := by simpa [broken] using bad
    rw [show SignedCut.polarity (IsingImprovement.graph F) (IsingImprovement.reference F) (edges.symm e)=1 from if_pos zero]
    simp [IsingSignedPatch.edgeCost,HotChain.mismatch,bad]

/-- The rebased, numbered capacity list evaluates exactly the original
physical cut at its supplied reference. -/
theorem numbered_weight (F : Formula d) (vertices : Spin (order F) ≃ Fin n) (edges : Bond (order F) ≃ Fin m)
    (mask : IsingTwoTrackVerifier.State F) : SignedCut.weight (numbered F vertices edges) (fun _ => false) (mask ∘ vertices.symm)=
      IsingImprovement.weight F mask := by
  let w (b : Bond (order F)) := if SignedCut.crosses (IsingImprovement.graph F) mask b then
    SignedCut.polarity (IsingImprovement.graph F) (IsingImprovement.reference F) b else 0
  calc _ = ∑ j : Fin m,w (edges.symm j) := by
         apply Finset.sum_congr rfl
         intro j _
         rw [numbered_polarity]
         simp only [w,SignedCut.crosses,numbered,SignedCutFlow.relative,SignedCutCoverBudget.numbered,Function.comp_apply,Equiv.symm_apply_apply]
       _ = _ := edges.symm.sum_comp w

theorem numbered_cover_lower (F : Formula d) (vertices : Spin (order F) ≃ Fin n) (edges : Bond (order F) ≃ Fin m)
    (C : Vector (Fin n) k) (covers : SignedCutFlow.Covers (numbered F vertices edges) C) : floor F+2≤k := by
  have cov := SignedCutCoverBudget.numbered_cover (IsingImprovement.graph F) vertices edges (IsingImprovement.reference F) C covers
  have enough : Covers F (SignedCutCoverBudget.physicalSet vertices C) := fun b bad => cov b (Finset.mem_filter.mp bad).2
  exact (cover_lower F _ enough).trans (SignedCutCoverBudget.physicalSet_card vertices C)

set_option maxHeartbeats 1000000 in
theorem numbered_cover_attained (F : Formula d) (vertices : Spin (order F) ≃ Fin n) (edges : Bond (order F) ≃ Fin m) :
    ∃ C : Vector (Fin n) (floor F+2),SignedCutFlow.Covers (numbered F vertices edges) C := by
  let addr : leftCover F ≃ Fin (floor F+2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,left_count])
  let C := Vector.ofFn (fun j => vertices (addr.symm j).val)
  refine ⟨C,(SignedCutFlow.covers_iff _ _).mpr ?_⟩
  intro e neg
  have bad : edges.symm e∈broken F := by rwa [numbered_negative,decide_eq_true_eq] at neg
  let v : leftCover F := ⟨(ends (edges.symm e)).1,Finset.mem_image_of_mem _ bad⟩
  refine Or.inl ⟨addr v,?_⟩
  calc _ = vertices (addr.symm (addr v)).val := SignedCutFlow.read_ofFn _ _
       _ = vertices v.val := congrArg (fun u : leftCover F => vertices u.val) (addr.symm_apply_apply v)
       _ = _ := rfl

theorem calls_lower (F : Formula d) (vertices : Spin (order F) ≃ Fin n) (edges : Bond (order F) ≃ Fin m)
    (C : Vector (Fin n) k) (covers : SignedCutFlow.Covers (numbered F vertices edges) C) :
    2^(floor F+2)≤(SignedCutFlow.optimize (numbered F vertices edges) C).calls := by
  rw [(SignedCutFlow.counts _ _).1]
  exact Nat.pow_le_pow_right (by decide) (numbered_cover_lower F vertices edges C covers)

theorem minimum_calls (F : Formula d) (vertices : Spin (order F) ≃ Fin n) (edges : Bond (order F) ≃ Fin m) :
    ∃ C : Vector (Fin n) (floor F+2),SignedCutFlow.Covers (numbered F vertices edges) C ∧
      (SignedCutFlow.optimize (numbered F vertices edges) C).calls=2^(floor F+2) := by
  obtain ⟨C,cover⟩ := numbered_cover_attained F vertices edges
  exact ⟨C,cover,(SignedCutFlow.counts _ _).1⟩

theorem quadratic_lower (F : Formula d) : order F*(order F-3)≤floor F+2 := by
  let N := order F
  have linear : 3*IsingSelectorRecords.m F≤2*N := by change 3*IsingSelectorRecords.m F≤2*(IsingSelectorRecords.n F+2*IsingSelectorRecords.m F); omega
  change N*(N-3)≤IsingListPatch.baseline (IsingSelectorRecords.n F) (IsingSelectorRecords.m F)+2*IsingGrid.offset F+2
  rw [IsingListPatch.baseline_formula]
  change N*(N-3)≤N*(N-1)-3*IsingSelectorRecords.m F+2*IsingGrid.offset F+2
  by_cases small : N<3
  · rw [show N-3=0 by omega,mul_zero]; omega
  · rw [show N-1=(N-3)+2 by omega,Nat.mul_add,Nat.mul_two]; omega

end PhysicalPnp.IsingReferenceMatching
