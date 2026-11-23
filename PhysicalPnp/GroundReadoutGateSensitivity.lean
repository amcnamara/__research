import PhysicalPnp.GroundReadoutGateCorruption

/-! Count critical-word/single-fault pairs on which a majority-closed binary
apparatus changes its answer in either direction. A fixed coordinate line has
one common fault. A passing fault can charge one gain to a rejected word there;
a failing fault can charge up to two losses from its other symbols. -/
namespace PhysicalPnp.GroundReadoutGateSensitivity

open GroundReadoutGateSoundLower (Row Closed criticalWord accepted)
open GroundReadoutGateCorruption (fault loss_neighbor)
open GroundReadoutGateBoundaryCount (ApartOnly)

private abbrev CriticalWords := GroundReadoutGateSoundLower.Word

noncomputable def changed (sign : Fin b→Bool) (R : Row b→Prop) : Finset (CriticalWords b × Fin b) := by
  classical exact Finset.univ.filter (fun p=>¬(R (criticalWord sign p.1) ↔ R (fault sign p.1 p.2)))

@[simp] theorem mem_changed (sign : Fin b→Bool) (R : Row b→Prop) (p : CriticalWords b × Fin b) :
    p∈changed sign R ↔ ¬(R (criticalWord sign p.1) ↔ R (fault sign p.1 p.2)) := by classical simp [changed]

private theorem line_fault (sign : Fin b→Bool) {x y : CriticalWords b} {i : Fin b} (apart : ApartOnly x y i) :
    fault sign x i=fault sign y i := by
  funext p
  by_cases h : p.1=i <;> simp [fault,criticalWord,h,apart.2]

/-- A rejected word's certificate applies to every accepted exposed row,
including a fault. It records the block and the local port. -/
private theorem ports (sign : Fin b→Bool) (R : Row b→Prop) (closed : Closed R) (y : CriticalWords b) :
    ∃I : Finset (Fin b), I.card≤2 ∧
      (¬R (criticalWord sign y) → ∀x,R x → ∃i∈I,∃j : Fin 3,x (i,j)≠criticalWord sign y (i,j)) := by
  classical
  by_cases no : ¬R (criticalWord sign y)
  · by_cases sites : Nonempty (Fin b)
    · letI : Nonempty (Fin b × Fin 3) := ⟨(Classical.choice sites,0)⟩
      obtain ⟨p,q,cert⟩ := GroundReadoutPairProjection.rejection_pair R closed _ no
      refine ⟨{p.1,q.1},Finset.card_le_two,fun _ x yes=>?_⟩
      exact (cert x yes).elim (fun left=>⟨p.1,by simp,p.2,left⟩) (fun right=>⟨q.1,by simp,q.2,right⟩)
    · refine ⟨∅,by simp,fun _ x yes=>?_⟩
      have same : x=criticalWord sign y := funext (fun p=>(sites ⟨p.1⟩).elim)
      exact (no (same ▸ yes)).elim
  · exact ⟨∅,by simp,fun bad=>(no bad).elim⟩

private noncomputable def charge (sign : Fin b→Bool) (R : Row b→Prop) (y : CriticalWords b) (i : Fin b) :
    Finset (CriticalWords b × Fin b) := by
  classical
  exact if R (fault sign y i) then {(y,i)} else
    (Finset.univ.erase (y i)).image (fun j=>(Function.update y i j,i))

private theorem charge_le (sign : Fin b→Bool) (R : Row b→Prop) (y : CriticalWords b) (i : Fin b) :
    (charge sign R y i).card≤2 := by
  classical
  unfold charge
  split_ifs
  · simp
  · exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide)

theorem changed_card_four (sign : Fin b→Bool) (R : Row b→Prop) (closed : Closed R) :
    (changed sign R).card≤4*(3^b-(accepted sign R).card) := by
  classical
  choose indices small cert using ports sign R closed
  let bundle (y : CriticalWords b) := (indices y).biUnion (charge sign R y)
  have bounded (y : CriticalWords b) : (bundle y).card≤4 :=
    (Finset.card_biUnion_le_card_mul _ _ 2 (fun i _=>charge_le sign R y i)).trans (Nat.mul_le_mul_right 2 (small y))
  have covered : changed sign R⊆ (accepted sign R)ᶜ.biUnion bundle := by
    rintro ⟨x,i⟩ mem
    have different := (mem_changed sign R (x,i)).mp mem
    by_cases yes : R (criticalWord sign x)
    · have lost : ¬R (fault sign x i) := fun h=>different ⟨fun _=>h,fun _=>yes⟩
      obtain ⟨y,apart,reject⟩ := loss_neighbor sign R closed x i yes lost
      obtain ⟨j,inJ,k,neq⟩ := cert y reject _ yes
      have index : j=i := by
        by_contra other
        exact neq (by simp only [criticalWord,apart.2 j other])
      subst j
      have lost_y : ¬R (fault sign y i) := (line_fault sign apart) ▸ lost
      apply Finset.mem_biUnion.mpr
      refine ⟨y,by simpa using reject,Finset.mem_biUnion.mpr ⟨i,inJ,?_⟩⟩
      rw [charge,if_neg lost_y]
      have same : Function.update y i (x i)=x := by
        funext j
        by_cases h : j=i
        · subst j
          exact Function.update_self ..
        · exact (Function.update_of_ne h _ _).trans (apart.2 j h).symm
      exact Finset.mem_image.mpr ⟨x i,Finset.mem_erase.mpr ⟨apart.1,Finset.mem_univ _⟩,
        congrArg (fun v : CriticalWords b=>(v,i)) same⟩
    · have gain : R (fault sign x i) := by
        by_contra missed
        exact different (iff_of_false yes missed)
      obtain ⟨j,inJ,k,neq⟩ := cert x yes _ gain
      have index : j=i := by
        by_contra other
        exact neq (by simp [fault,other])
      subst j
      apply Finset.mem_biUnion.mpr
      refine ⟨x,by simpa using yes,Finset.mem_biUnion.mpr ⟨i,inJ,?_⟩⟩
      simp [charge,gain]
  have bound := (Finset.card_le_card covered).trans (Finset.card_biUnion_le_card_mul _ _ 4 (fun y _=>bounded y))
  simpa only [Finset.card_compl,CriticalWords,GroundReadoutGateSoundLower.Word,Fintype.card_fun,Fintype.card_fin,Nat.mul_comm 4] using bound

theorem changed_card_refined (sign : Fin b→Bool) (R : Row b→Prop) (closed : Closed R) :
    (changed sign R).card≤6*(3^b-(accepted sign R).card) :=
  (changed_card_four sign R closed).trans (Nat.mul_le_mul_right _ (by decide))

theorem changed_card_absolute (sign : Fin b→Bool) (R : Row b→Prop) (closed : Closed R) :
    (changed sign R).card≤4*3^b :=
  (changed_card_four sign R closed).trans (Nat.mul_le_mul_left 4 (Nat.sub_le ..))

theorem changed_card_le (sign : Fin b→Bool) (R : Row b→Prop) (closed : Closed R) :
    (changed sign R).card≤6*3^b :=
  (changed_card_refined sign R closed).trans (Nat.mul_le_mul_left 6 (Nat.sub_le ..))

end PhysicalPnp.GroundReadoutGateSensitivity
