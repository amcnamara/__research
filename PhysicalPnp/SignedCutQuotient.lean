import PhysicalPnp.SignedCut

/-! Undo the square-patch routing of an arbitrary signed pair list. Relative
to a lifted reference, source cuts lift with doubled weight, and majority
rounding takes physical cuts back to source cuts. -/

namespace PhysicalPnp.SignedCutQuotient

open IsingListPatch (Source order lift sourceEnergy physicalEnergy)

abbrev State (n m : ℕ) := IsingPatchLayout.State (order n m)
def graph (F : Source n m) := SignedCut.ofPatch (IsingListPatch.cableSign F)
def sourceWeight (F : Source n m) (x u : Fin n→Bool) := SignedCut.weight (SignedCut.ofListSource F) x u
def physicalWeight (F : Source n m) (x : Fin n→Bool) := SignedCut.weight (graph F) (lift F x)

theorem lift_flip (F : Source n m) (x u : Fin n→Bool) :
    lift F (SignedCut.flip x u)=SignedCut.flip (lift F x) (lift F u) := by
  funext v
  simp only [lift,IsingSignedPatch.lift,Function.comp_apply,SignedCut.flip,IsingListPatch.extend]
  split_ifs <;> rfl

theorem rounded_lift (F : Source n m) (s : Fin n→Bool) : IsingListPatch.rounded F (lift F s)=s := by
  funext v
  let r := IsingListPatch.original m v
  change IsingSignedPatch.majority (fun i j => lift F s (.inl (r,i,j)))=s v
  rw [funext (fun i => funext (fun j => IsingListPatch.lift_original F s v i j))]
  cases s v <;> simp [IsingSignedPatch.majority,IsingConsensus.error,HotChain.mismatch]

/-- Round the changed spin configuration, then take differences from the
original source orientation. This is executable on any physical mask. -/
def project (F : Source n m) (x : Fin n→Bool) (S : State n m) : Fin n→Bool :=
  SignedCut.flip x (IsingListPatch.rounded F (SignedCut.flip (lift F x) S))

private theorem total_votes (N : ℕ) (p : IsingConsensus.Patch (IsingPatchNetwork.width N)) :
    IsingConsensus.error p true+IsingConsensus.error p false=N*4+1 := by
  have one (b : Bool) : HotChain.mismatch b true+HotChain.mismatch b false=1 := by cases b <;> decide
  simp [IsingConsensus.error,← Finset.sum_add_distrib,one,IsingPatchNetwork.width]

private theorem majority_xor (N : ℕ) (b : Bool) (p : IsingConsensus.Patch (IsingPatchNetwork.width N)) :
    IsingSignedPatch.majority (fun r c => b ^^ p r c)=(b ^^ IsingSignedPatch.majority p) := by
  cases b
  · simp
  · have err (a : Bool) :
        IsingConsensus.error (fun r c => !(p r c)) a=IsingConsensus.error p (!a) := by
      apply Finset.sum_congr rfl
      intro r _
      change HotChain.mismatch (!(p r 0)) a=HotChain.mismatch (p r 0) (!a)
      cases p r 0 <;> cases a <;> decide
    have votes := total_votes N p
    have reverse : (IsingConsensus.error p false<IsingConsensus.error p true) ↔
        ¬IsingConsensus.error p true<IsingConsensus.error p false := by omega
    simp [IsingSignedPatch.majority,err,reverse]
    by_cases lt : IsingConsensus.error p true<IsingConsensus.error p false <;> simp_all

/-- Each source patch has an odd number of boundary spins and the lifted
reference is constant on it. Majority therefore reads the cut directly. -/
theorem project_eq_rounded (F : Source n m) (x : Fin n→Bool) (S : State n m) :
    project F x S=IsingListPatch.rounded F S := by
  have eq : IsingListPatch.rounded F (SignedCut.flip (lift F x) S)=SignedCut.flip x (IsingListPatch.rounded F S) := by
    funext i
    let p : IsingConsensus.Patch (IsingPatchNetwork.width (order n m)) :=
      fun r c => S (.inl (IsingListPatch.original m i,r,c))
    change IsingSignedPatch.majority (fun r c => lift F x (.inl (IsingListPatch.original m i,r,c)) ^^ p r c)=
      (x i ^^ IsingSignedPatch.majority p)
    simp only [IsingListPatch.lift_original]
    exact majority_xor _ _ _
  rw [project,eq,SignedCut.flip_between]

abbrev Boundary (n m : ℕ) := Fin n × IsingPatchLayout.Side (order n m)

def readBoundary (n m : ℕ) (S : State n m) (p : Boundary n m) := S (.inl (IsingListPatch.original m p.1,p.2,0))

def decodeBoundary (n m : ℕ) (bits : Boundary n m→Bool) (i : Fin n) :=
  decide (2*order n m+1≤(Finset.univ.filter (fun r => bits (i,r)=true)).card)

theorem boundary_count (n m : ℕ) : Fintype.card (Boundary n m)=n*(4*(n+2*m)+1) := by
  simp [Boundary,IsingPatchLayout.Side,IsingPatchNetwork.width,IsingListPatch.order,Nat.mul_comm]

/-- One read per original patch-boundary site suffices to return the
projected cut. Routed wires and all private patch spins can be discarded. -/
theorem decode_boundary (F : Source n m) (x : Fin n→Bool) (S : State n m) :
    decodeBoundary n m (readBoundary n m S)=project F x S := by
  rw [project_eq_rounded]
  funext i
  let N := order n m
  let p : IsingConsensus.Patch (IsingPatchNetwork.width N) := fun r c => S (.inl (IsingListPatch.original m i,r,c))
  let tally := (Finset.univ.filter (fun r => readBoundary n m S (i,r)=true)).card
  have count : tally=IsingConsensus.error p false := by
    unfold tally
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro r _
    change (if p r 0=true then 1 else 0)=HotChain.mismatch (p r 0) false
    cases p r 0 <;> rfl
  have votes := total_votes N p
  change decide (2*N+1≤tally)=decide (IsingConsensus.error p true<IsingConsensus.error p false)
  exact decide_eq_decide.mpr (by omega)

theorem project_lift (F : Source n m) (x u : Fin n→Bool) : project F x (lift F u)=u := by
  rw [project,← lift_flip,rounded_lift,SignedCut.flip_between]

theorem source_difference (F : Source n m) (x u : Fin n→Bool) : sourceWeight F x u=
    (sourceEnergy F (SignedCut.flip x u):ℤ)-(sourceEnergy F x:ℤ) := SignedCut.weight_eq _ _ _

theorem physical_difference (F : Source n m) (x : Fin n→Bool) (S : State n m) : physicalWeight F x S=
    (physicalEnergy F (SignedCut.flip (lift F x) S):ℤ)-(physicalEnergy F (lift F x):ℤ) := SignedCut.weight_eq _ _ _

theorem lift_weight (F : Source n m) (x u : Fin n→Bool) : physicalWeight F x (lift F u)=2*sourceWeight F x u := by
  rw [physical_difference,← lift_flip,IsingListPatch.lift_energy,IsingListPatch.lift_energy,source_difference]
  omega

theorem project_weight (F : Source n m) (x : Fin n→Bool) (S : State n m) : 2*sourceWeight F x (project F x S)≤physicalWeight F x S := by
  have lower := IsingListPatch.rounded_le F (SignedCut.flip (lift F x) S)
  rw [source_difference,project,SignedCut.flip_between,physical_difference,IsingListPatch.lift_energy]
  omega

/-- The lift is a least-weight representative of each projected source cut. -/
theorem fiber_minimum (F : Source n m) (x u : Fin n→Bool) :
    project F x (lift F u)=u ∧ physicalWeight F x (lift F u)=2*sourceWeight F x u ∧
    ∀ S,project F x S=u → physicalWeight F x (lift F u)≤physicalWeight F x S := by
  refine ⟨project_lift F x u,lift_weight F x u,?_⟩
  intro S same
  exact (lift_weight F x u).le.trans (same ▸ project_weight F x S)

theorem negative_iff (F : Source n m) (x : Fin n→Bool) :
    (∃ S,physicalWeight F x S<0) ↔ ∃ u,sourceWeight F x u<0 := by
  constructor
  · rintro ⟨S,low⟩
    exact ⟨project F x S,by have := project_weight F x S; omega⟩
  · rintro ⟨u,low⟩
    exact ⟨lift F u,by rw [lift_weight]; omega⟩

def IsMinimum (f : X→ℤ) (v : ℤ) := (∀ x,v≤f x) ∧ ∃x,f x=v

theorem minimum_iff (F : Source n m) (x : Fin n→Bool) (v : ℤ) :
    IsMinimum (physicalWeight F x) v ↔ ∃ z,IsMinimum (sourceWeight F x) z ∧ v=2*z := by
  constructor
  · rintro ⟨lower,S,best⟩
    let u := project F x S
    have a := project_weight F x S
    have b := lower (lift F u)
    rw [best] at a
    rw [lift_weight] at b
    have value : v=2*sourceWeight F x u := le_antisymm b a
    refine ⟨sourceWeight F x u,⟨?_,u,rfl⟩,value⟩
    intro t
    have bound := lower (lift F t)
    rw [lift_weight,value] at bound
    omega
  · rintro ⟨z,⟨low,u,best⟩,rfl⟩
    refine ⟨fun S => ?_,lift F u,by rw [lift_weight,best]⟩
    exact (Int.mul_le_mul_of_nonneg_left (low _) (by decide : (0:ℤ)≤2)).trans (project_weight F x S)

end PhysicalPnp.SignedCutQuotient
