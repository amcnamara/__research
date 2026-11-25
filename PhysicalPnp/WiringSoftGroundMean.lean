import PhysicalPnp.WiringGroundMean
import PhysicalPnp.WiringSoftGroundPacking

/-! On the same two raw circle files, Boolean wires attain the sharp
unit-penalty gap. The negative configuration leaves three rows empty and
every other row has exactly one occupied port. -/
namespace PhysicalPnp.WiringSoftGroundMean
open WiringGroundMean (stations chart core triangle copy file core_step core_last triangle_step triangle_last)
open SharingCircle (rot)
open WiringSoftGround (row bits penalty energy)

private def coreChoice (i : Fin 12) := decide (i=1 ∨ i=6 ∨ i=8)
private def tailChoice (c : Fin 3) := decide (c=1)

/-- Occupy core stations 1, 6 and 8, then the middle site of each triangle. -/
def candidate (j : ℕ) (i : Fin (stations j)) : Bool :=
  ((chart j).symm i).elim coreChoice (fun p=>tailChoice p.2)

private theorem at_core (j : ℕ) (i : Fin 12) : bits (candidate j) (core j i)=bits coreChoice i := by
  simp [candidate,core,bits]

private theorem at_tail (k : Fin j) (c : Fin 3) :
    bits (candidate j) (triangle k c)=bits tailChoice c := by simp [candidate,triangle,bits]

private theorem next_core (j : ℕ) (i : Fin 12) :
    bits (candidate j) (rot _ (core j i))=bits coreChoice (rot 12 i) := by
  by_cases h:i.val+1<12
  · rw [core_step j i h,at_core]
  · obtain rfl : i=11 := Fin.ext (by have hi:=i.isLt;change i.val=11;omega)
    rw [core_last]
    split
    · exact at_tail ..
    · exact at_core ..

private theorem next_tail (k : Fin j) (c : Fin 3) :
    bits (candidate j) (rot _ (triangle k c))=bits tailChoice (rot 3 c) := by
  by_cases h:c.val+1<3
  · rw [triangle_step k c h,at_tail]
  · obtain rfl : c=2 := Fin.ext (by have hi:=c.isLt;change c.val=2;omega)
    rw [triangle_last]
    split
    · exact at_tail ..
    · exact at_core ..

private def coreResidual (i : Fin 12) : ℤ := if i=2 ∨ i=10 ∨ i=11 then -1 else 0

theorem core_residual (j : ℕ) (i : Fin 12) :
    row (rot _) (copy j false) (bits (candidate j)) (core j i)=coreResidual i := by
  unfold row
  rw [next_core,WiringGroundMean.copy_core,at_core,at_core]
  have tab : ∀i:Fin 12,bits coreChoice i+bits coreChoice (rot 12 i)+
      bits coreChoice (WiringProbeExchange.wiring false i)-1=coreResidual i := by decide
  exact tab i

theorem tail_residual (k : Fin j) (c : Fin 3) :
    row (rot _) (copy j false) (bits (candidate j)) (triangle k c)=0 := by
  unfold row
  rw [next_tail,WiringGroundMean.copy_triangle,at_tail,at_tail]
  fin_cases c <;> decide

/-- Full signed residual profile, which also rules out collisions. -/
theorem residual (j : ℕ) (i : Fin (stations j)) :
    row (rot _) (copy j false) (bits (candidate j)) i=
      if i=core j 2 ∨ i=core j 10 ∨ i=core j 11 then -1 else 0 := by
  obtain ⟨s,rfl⟩ := (chart j).surjective i
  rcases s with v|⟨k,c⟩
  · change row _ _ _ (core j v)=_
    rw [core_residual]
    simp [coreResidual,core]
  · change row _ _ _ (triangle k c)=_
    rw [tail_residual]
    simp [core]

theorem empty_rows (j : ℕ) :
    Finset.univ.filter (fun i=>row (rot _) (copy j false) (bits (candidate j)) i = -1)
      = {core j 2,core j 10,core j 11} := by
  ext i
  by_cases h:i=core j 2 ∨ i=core j 10 ∨ i=core j 11 <;> simp [residual,h] <;> tauto

theorem candidate_wires (j : ℕ) : WiringIntegerGround.energy (bits (candidate j))=3+j := by
  unfold WiringIntegerGround.energy
  rw [←Equiv.sum_comp (chart j) (fun i=>(bits (candidate j) i)^2),
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑i:Fin 12,(bits (candidate j) (core j i))^2)+
    (∑k:Fin j,∑c:Fin 3,(bits (candidate j) (triangle k c))^2)=_
  have first : (∑i:Fin 12,(bits coreChoice i)^2)=3 := by decide
  have one : (∑c:Fin 3,(bits tailChoice c)^2)=1 := by decide
  simp [at_core,at_tail,first,one]

theorem candidate_penalty (j : ℕ) : penalty (rot _) (copy j false) (bits (candidate j))=3 := by
  unfold penalty
  let r := row (rot _) (copy j false) (bits (candidate j))
  change (∑i,(r i)^2)=3
  rw [←Equiv.sum_comp (chart j) (fun i=>(r i)^2),Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑i:Fin 12,(r (core j i))^2)+(∑k:Fin j,∑c:Fin 3,(r (triangle k c))^2)=3
  have terms : (∑i:Fin 12,(coreResidual i)^2)=3 := by decide
  simp [r,core_residual,tail_residual,terms]

theorem candidate_energy (j : ℕ) : energy (rot _) (copy j false) (bits (candidate j))=6+j := by
  rw [energy,candidate_wires,candidate_penalty]
  ring

open private mass bits_sq from PhysicalPnp.WiringSoftGroundPacking

theorem selected_count (j : ℕ) : (WiringSoftGround.Packing.support (candidate j)).card=3+j := by
  have h := mass (WiringSoftGround.Packing.support (candidate j))
  rw [WiringSoftGround.Packing.selected_support] at h
  have x := candidate_wires j
  simp only [WiringIntegerGround.energy,bits_sq] at x
  omega

theorem no_collisions (j : ℕ) :
    WiringSoftGround.Packing.collisions (rot _) (copy j false)
      (WiringSoftGround.Packing.support (candidate j))=0 := by
  have h := WiringSoftGround.Packing.energy_bits (rot _) (copy j false) (candidate j)
  rw [candidate_energy,selected_count] at h
  have count : (stations j : ℤ)=12+3*j := by norm_num [stations]
  rw [count] at h
  simp only [Nat.cast_add,Nat.cast_ofNat] at h
  omega

/-- Every row has three distinct physical ports, including both kinds of
seam and the unextended twelve-station circle. -/
theorem proper (j : ℕ) (live : Bool) (i : Fin (stations j)) :
    i≠rot (stations j) i ∧ i≠copy j live i ∧ rot (stations j) i≠copy j live i := by
  refine ⟨?_,?_⟩
  · intro h
    have idx := congrArg Fin.val h
    rw [WiringCrossed.rotate_value] at idx
    unfold stations at idx
    split at idx <;> omega
  obtain ⟨u,rfl⟩ := (chart j).surjective i
  rcases u with v|⟨k,c⟩
  · change core j v≠copy j live (core j v) ∧ rot _ (core j v)≠copy j live (core j v)
    rw [WiringGroundMean.copy_core]
    have old : ∀b,∀v:Fin 12,v≠WiringProbeExchange.wiring b v ∧ rot 12 v≠WiringProbeExchange.wiring b v := by decide
    have inj : Function.Injective (core j) := fun _ _ h=>Sum.inl.inj ((chart j).injective h)
    refine ⟨fun h=>(old live v).1 (inj h),?_⟩
    by_cases h:v.val+1<12
    · rw [core_step j v h]
      exact fun eq=>(old live v).2 (inj eq)
    · obtain rfl : v=11 := Fin.ext (by have hi:=v.isLt;change v.val=11;omega)
      rw [core_last]
      split
      · exact fun eq=>Sum.noConfusion ((chart j).injective eq)
      · exact fun eq=>(old live 11).2 (inj eq)
  · change triangle k c≠copy j live (triangle k c) ∧ rot _ (triangle k c)≠copy j live (triangle k c)
    rw [WiringGroundMean.copy_triangle]
    have old : ∀c:Fin 3,c≠(rot 3).symm c ∧ rot 3 c≠(rot 3).symm c := by decide
    have inj : Function.Injective (triangle k) :=
      fun _ _ h=>congrArg Prod.snd (Sum.inr.inj ((chart j).injective h))
    refine ⟨fun eq=>(old c).1 (inj eq),?_⟩
    by_cases h:c.val+1<3
    · rw [triangle_step k c h]
      exact fun eq=>(old c).2 (inj eq)
    · obtain rfl : c=2 := Fin.ext (by have hi:=c.isLt;change c.val=2;omega)
      rw [triangle_last]
      split
      · intro eq
        have h := congrArg (fun z : Fin j×Fin 3=>z.1.val) (Sum.inr.inj ((chart j).injective eq))
        change k.val+1=k.val at h
        omega
      · exact fun eq=>Sum.noConfusion ((chart j).injective eq)

def minimum (j : ℕ) (live : Bool) : ℤ :=
  WiringSoftGround.Packing.ground (rot (stations j)) (copy j live)

theorem minimum_exact (j : ℕ) (live : Bool) :
    minimum j live=(if live then (4:ℤ) else 6)+j := by
  cases live with
  | true =>
    have h := (WiringSoftGround.Packing.sat_iff _ _).mpr ((WiringGroundMean.file_iff j true).mpr rfl)
    change 3*minimum j true=(stations j:ℤ) at h
    simp only [stations,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
    change minimum j true=4+j
    omega
  | false =>
    have no : ¬HistoryCNF.BinarySAT (file j false) :=
      fun h=>Bool.noConfusion ((WiringGroundMean.file_iff j false).mp h)
    obtain ⟨a,ha⟩ := WiringSoftGround.Packing.ground_attained (rot (stations j)) (copy j false)
    have low := WiringSoftGround.gap_at _ _ (show stations j=3*(4+j) by unfold stations;omega) no (bits a)
    rw [ha,Nat.cast_add,Nat.cast_ofNat] at low
    have high := WiringSoftGround.Packing.ground_le (rot (stations j)) (copy j false) (candidate j)
    rw [candidate_energy] at high
    change WiringSoftGround.Packing.ground (rot (stations j)) (copy j false)=6+j
    exact le_antisymm high (by linarith only [low])

theorem candidate_optimal (j : ℕ) :
    energy (rot _) (copy j false) (bits (candidate j))=minimum j false := by
  rw [candidate_energy,minimum_exact]
  rfl

/-- Both physical measurement scales agree on this pair. -/
noncomputable def mean (j : ℕ) (live : Bool) : ℝ := (minimum j live:ℝ)/(stations j:ℝ)

theorem mean_eq (j : ℕ) (live : Bool) : mean j live=WiringGroundMean.mean j live := by
  rw [mean,WiringGroundMean.mean,minimum_exact,WiringGroundMean.minimum_exact]
  cases live <;> norm_num

theorem midpoint_error (j : ℕ) (live : Bool) :
    |WiringGroundMean.midpoint j-mean j live|=1/(stations j:ℝ) := by
  rw [mean_eq,WiringGroundMean.midpoint_error]

theorem strict_sensor (j : ℕ) (live : Bool) (read : ℝ)
    (h : |read-mean j live|<1/(stations j:ℝ)) :
    read<WiringGroundMean.midpoint j ↔ HistoryCNF.BinarySAT (file j live) := by
  rw [mean_eq] at h
  exact WiringGroundMean.strict_sensor (by unfold stations;omega) _ _
    (WiringGroundMean.witness_rows j live) read h

theorem closed_ambiguity (j : ℕ) (classify : ℕ→ℕ→ℝ→Bool) :
    ∃live, |WiringGroundMean.midpoint j-mean j live|≤1/(stations j:ℝ) ∧
      ¬(classify (stations j) (file j live).length (WiringGroundMean.midpoint j)=true ↔
        HistoryCNF.BinarySAT (file j live)) := by
  simpa only [mean_eq] using WiringGroundMean.closed_ambiguity j classify

end PhysicalPnp.WiringSoftGroundMean
