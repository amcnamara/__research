import PhysicalPnp.IsingSpatialWitness

/-! Either sign may be assigned to the last segment of each routed cable.
Every remaining segment and patch bond prefers equal spins. -/

namespace PhysicalPnp.IsingSignedPatch

open IsingPatchNetwork (Cable Field terminal)
open IsingPatchLayout (Bond Spin State len ends station steps steps_eq fieldEquiv)
open IsingSpatialWitness (label)

def edgeCost (neg a b : Bool) := HotChain.mismatch a (if neg then !b else b)

def negative (neg : Cable N→Bool) : Bond N → Bool
  | .inr (.inr ⟨e,j⟩) => if j.val=len e then neg e else false
  | _ => false

def bondCost (neg : Cable N→Bool) (x : State N) (b : Bond N) :=
  edgeCost (negative neg b) (x (ends b).1) (x (ends b).2)

def physicalEnergy (neg : Cable N→Bool) (x : State N) := ∑ b,bondCost neg x b
def logicalEnergy (neg : Cable N→Bool) (s : Fin N→Bool) := ∑ e,edgeCost (neg e) (s e.1.val.1) (s e.1.val.2)
def lift (s : Fin N→Bool) : State N := s ∘ label

theorem unit_cost (neg : Cable N→Bool) (x : State N) (b : Bond N) : bondCost neg x b≤1 := by
  unfold bondCost edgeCost HotChain.mismatch
  split_ifs <;> decide

def macroEnergy (neg : Cable N→Bool) (x : Field (@len N)) :=
  (∑ i,IsingConsensus.energy (x.1 i)) + ∑ e,HotChain.energy (len e) (terminal x.1 e false)
    (if neg e then !(terminal x.1 e true) else terminal x.1 e true) (x.2 e)

private theorem signed_line (n : ℕ) (q : Bool) (v : Fin (n+2)→Bool) :
    (∑ j : Fin (n+1),edgeCost (if j.val=n then q else false) (v j.castSucc) (v j.succ))=
      HotChain.energy n (v 0) (if q then !(v (Fin.last (n+1))) else v (Fin.last (n+1)))
        (fun k => v k.castSucc.succ) := by
  induction n with
  | zero => simp [edgeCost,HotChain.energy]
  | succ n ih =>
    rw [Fin.sum_univ_succ,HotChain.energy]
    simpa only [Fin.val_zero,Nat.zero_ne_add_one,if_false,Fin.val_succ,Nat.add_right_cancel_iff]
      using congrArg (HotChain.mismatch (v 0) (v (0:Fin (n+2)).succ) + ·) (ih (Fin.tail v))

theorem cable_energy (neg : Cable N→Bool) (x : Field (@len N)) (e : Cable N) :
    (∑ j : Fin (len e+1),bondCost neg (fieldEquiv N x) (.inr (.inr ⟨e,j⟩)))=
      HotChain.energy (len e) (terminal x.1 e false)
        (if neg e then !(terminal x.1 e true) else terminal x.1 e true) (x.2 e) := by
  let v (i : Fin (len e+2)) := fieldEquiv N x (station e i.val (by have := i.isLt; rw [← steps_eq]; omega))
  change (∑ j : Fin (len e+1),edgeCost (if j.val=len e then neg e else false) (v j.castSucc) (v j.succ))=_
  rw [signed_line]
  have plus := steps_eq e
  have pos : 0<steps e := by omega
  have first : v 0=terminal x.1 e false := by simp [v,station,fieldEquiv,IsingPatchLayout.endpoint,terminal]
  have last : v (Fin.last (len e+1))=terminal x.1 e true := by
    simp [v,station,fieldEquiv,IsingPatchLayout.endpoint,terminal,plus,pos.ne']
  have inside (k : Fin (len e)) : v k.castSucc.succ=x.2 e k := by
    have hk := k.isLt
    simp [v,station,fieldEquiv,show k.val+1≠steps e by omega]
  rw [first,last,funext inside]

theorem energy_eq (neg : Cable N→Bool) (x : Field (@len N)) :
    physicalEnergy neg (fieldEquiv N x)=macroEnergy neg x := by
  unfold physicalEnergy macroEnergy
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [cable_energy,IsingConsensus.energy,Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 2 <;> simp only [IsingPatchLayout.Horizontal,IsingPatchLayout.Vertical,Fintype.sum_prod_type,bondCost,
    negative,edgeCost,ends,fieldEquiv,Equiv.coe_fn_mk,IsingConsensus.line,Bool.false_eq_true,if_false]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Read the boundary majority at a patch. A tie selects false. -/
def majority (x : IsingConsensus.Patch k) := decide (IsingConsensus.error x true < IsingConsensus.error x false)

theorem majority_bound (x : IsingConsensus.Patch k) : IsingConsensus.error x (majority x)≤IsingConsensus.energy x := by
  obtain ⟨b,bound⟩ := IsingConsensus.round x
  cases b <;> by_cases h : IsingConsensus.error x true < IsingConsensus.error x false <;>
    simp [majority,h] <;> omega

def rounded (x : State N) (i : Fin N) := majority (fun r c => x (.inl (i,r,c)))

private theorem macro_round (neg : Cable N→Bool) (x : Field (@len N)) :
    logicalEnergy neg (fun i => majority (x.1 i))≤macroEnergy neg x := by
  let b i := majority (x.1 i)
  have repair : ∀ q a b u v : Bool,edgeCost q a b≤
      (HotChain.mismatch u a+HotChain.mismatch v b)+edgeCost q u v := by decide
  have perCable (e : Cable N) : edgeCost (neg e) (b e.1.val.1) (b e.1.val.2)≤
      (HotChain.mismatch (terminal x.1 e false) (b e.1.val.1)+HotChain.mismatch (terminal x.1 e true) (b e.1.val.2))+
      HotChain.energy (len e) (terminal x.1 e false) (if neg e then !(terminal x.1 e true) else terminal x.1 e true) (x.2 e) :=
    (repair _ _ _ _ _).trans (Nat.add_le_add_left (IsingConsensus.path_lower _ _ _ _) _)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => perCable e)
  rw [Finset.sum_add_distrib] at all
  have patch := (IsingPatchNetwork.summed_errors x.1 b).trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => majority_bound (x.1 i)))
  exact all.trans (Nat.add_le_add_right patch _)

/-- Boundary-majority rounding never increases the energy. -/
theorem rounded_le (neg : Cable N→Bool) (x : State N) : logicalEnergy neg (rounded x)≤physicalEnergy neg x := by
  obtain ⟨f,rfl⟩ := (fieldEquiv N).surjective x
  rw [energy_eq]
  exact macro_round neg f

theorem round_energy (neg : Cable N→Bool) (x : State N) : ∃ s,logicalEnergy neg s≤physicalEnergy neg x :=
  ⟨rounded x,rounded_le neg x⟩

private theorem label_at (e : Cable N) (t : ℕ) (bound : t≤steps e) :
    label (station e t bound)=if t=steps e then e.1.val.2 else e.1.val.1 := by
  have pos : 0<steps e := by rw [← steps_eq]; omega
  by_cases zero : t=0
  · subst t
    simp [station,IsingPatchLayout.endpoint,label,IsingPatchMarginals.label,pos.ne',pos.ne]
  · by_cases last : t=steps e <;>
      simp [station,zero,last,IsingPatchLayout.endpoint,label,IsingPatchMarginals.label,pos.ne']

section Collapse

variable {R : Type*} [AddCommMonoid R]

/-- Each interior wire has the starting label at both ends. A bond indexed
by the last path station reads the two distinct logical endpoints. -/
theorem last_bond (neg : Cable N→Bool) (f : Bool→Fin N→Fin N→R) (diag : ∀ i,f false i i=0)
    (e : Cable N) (j : Fin (len e+1)) :
    f (negative neg (.inr (.inr ⟨e,j⟩))) (label (ends (.inr (.inr ⟨e,j⟩))).1) (label (ends (.inr (.inr ⟨e,j⟩))).2)=
      if j=Fin.last (len e) then f (neg e) e.1.val.1 e.1.val.2 else 0 := by
  have early : j.val≠steps e := by have := j.isLt; rw [← steps_eq]; omega
  have last : j.val+1=steps e ↔ j.val=len e := by rw [← steps_eq]; omega
  simp only [negative,ends,label_at,if_neg early,last,Fin.ext_iff,Fin.val_last]
  by_cases eq : j.val=len e <;> simp [eq,diag]

theorem collapse (neg : Cable N→Bool) (f : Bool→Fin N→Fin N→R) (diag : ∀ i,f false i i=0) :
    (∑ b : Bond N,f (negative neg b) (label (ends b).1) (label (ends b).2))=
      ∑ e : Cable N,f (neg e) e.1.val.1 e.1.val.2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  have horiz (b : IsingPatchLayout.Horizontal N) :
      f (negative neg (.inl b)) (label (ends (.inl b)).1) (label (ends (.inl b)).2)=0 := by
    rcases b with ⟨i,r,c⟩
    exact diag i
  have vert (b : IsingPatchLayout.Vertical N) :
      f (negative neg (.inr (.inl b))) (label (ends (.inr (.inl b))).1) (label (ends (.inr (.inl b))).2)=0 := by
    rcases b with ⟨i,r,c⟩
    exact diag i
  simp only [horiz,vert,last_bond neg f diag,Finset.sum_const_zero,zero_add,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end Collapse

/-- Copy a logical assignment through every patch and cable. Only the
terminal bond of each cable can charge its signed logical interaction. -/
theorem lift_energy (neg : Cable N→Bool) (s : Fin N→Bool) : physicalEnergy neg (lift s)=logicalEnergy neg s :=
  collapse neg (fun q i j => edgeCost q (s i) (s j)) (fun i => by simp [edgeCost,HotChain.mismatch])

theorem lower_iff (neg : Cable N→Bool) (n : ℕ) : (∀ x,n≤physicalEnergy neg x) ↔ ∀ s,n≤logicalEnergy neg s := by
  constructor
  · intro bound s
    rw [← lift_energy neg s]
    exact bound _
  · intro bound x
    exact (bound _).trans (rounded_le neg x)

noncomputable def meanCost (neg : Bool) (r : ℝ) := if neg then (1+r)/2 else (1-r)/2
def pullback (M : Fin N→Fin N→ℝ) (u v : Spin N) := M (label u) (label v)
noncomputable def logicalPredicted (neg : Cable N→Bool) (M : Fin N→Fin N→ℝ) :=
  ∑ e,meanCost (neg e) (M e.1.val.1 e.1.val.2)
noncomputable def tablePredicted (neg : Cable N→Bool) (P : Spin N→Spin N→ℝ) :=
  ∑ b,meanCost (negative neg b) (P (ends b).1 (ends b).2)
noncomputable def physicalPredicted (neg : Cable N→Bool) (M : Fin N→Fin N→ℝ) := tablePredicted neg (pullback M)

theorem predicted_eq (neg : Cable N→Bool) (M : Fin N→Fin N→ℝ) (diagonal : ∀ i,M i i=1) :
    physicalPredicted neg M=logicalPredicted neg M :=
  collapse neg (fun q i j => meanCost q (M i j)) (fun i => by simp [meanCost,diagonal])

end PhysicalPnp.IsingSignedPatch
