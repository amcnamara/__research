import PhysicalPnp.ClauseTwoTerminalCNF

/-! A clause selector is an odd subset of its available occurrence addresses.
Once a distinguished available occurrence is removed, every subset of the
remaining addresses determines exactly one such selector. -/
namespace PhysicalPnp.ClauseTwoTerminal.Multiplicity

abbrev Pick {q : ℕ} (s : Finset (Fin q)) := {u : Finset (Fin q) // u⊆s ∧ Odd u.card}

def available (W : Wiring v c q) (a : Fin v→Bool) (j : Fin c) :=
  Finset.univ.filter fun k=>(W k).clauseId=j ∧ a (W k).variableId≠(W k).blocked

abbrev Selections (W : Wiring v c q) (a : Fin v→Bool) := ∀j,Pick (available W a j)

private theorem erased_odd_injective (s : Finset (Fin q)) (i : Fin q) :
    Function.Injective (fun u : Pick s=>u.val.erase i) := by
  intro u w eq
  change u.val.erase i=w.val.erase i at eq
  apply Subtype.ext
  by_cases hu : i∈u.val <;> by_cases hw : i∈w.val
  · simpa only [Finset.insert_erase hu,Finset.insert_erase hw] using congrArg (insert i) eq
  · have e:=congrArg Finset.card eq
    rw [Finset.card_erase_of_mem hu,Finset.erase_eq_of_not_mem hw] at e
    have a:=(Nat.odd_iff.mp u.property.2); have b:=(Nat.odd_iff.mp w.property.2)
    omega
  · have e:=congrArg Finset.card eq
    rw [Finset.card_erase_of_mem hw,Finset.erase_eq_of_not_mem hu] at e
    have a:=(Nat.odd_iff.mp u.property.2); have b:=(Nat.odd_iff.mp w.property.2)
    omega
  · simpa only [Finset.erase_eq_of_not_mem hu,Finset.erase_eq_of_not_mem hw] using eq

noncomputable def eraseChoice (s : Finset (Fin q)) (i : Fin q) (hit : i∈s) :
    Pick s ≃ ↥(s.erase i).powerset := by
  let f (u : Pick s) : ↥(s.erase i).powerset :=
    ⟨u.val.erase i,Finset.mem_powerset.mpr (Finset.erase_subset_erase i u.property.1)⟩
  apply Equiv.ofBijective f
  refine ⟨fun _ _ e=>erased_odd_injective s i (congrArg Subtype.val e),?_⟩
  intro z
  have sub:=Finset.mem_powerset.mp z.property
  have outside : i∉z.val := fun h=>Finset.not_mem_erase i s (sub h)
  have small:=sub.trans (Finset.erase_subset i s)
  by_cases odd : Odd z.val.card
  · exact ⟨⟨_,small,odd⟩,Subtype.ext (Finset.erase_eq_of_not_mem outside)⟩
  · refine ⟨⟨insert i z.val,Finset.insert_subset hit small,?_⟩,Subtype.ext ?_⟩
    · rw [Finset.card_insert_of_not_mem outside,Nat.odd_iff] ; rw [Nat.odd_iff] at odd; omega
    · exact Finset.erase_insert outside

theorem pick_card (s : Finset (Fin q)) : Nat.card (Pick s)=if s.Nonempty then 2^(s.card-1) else 0 := by
  by_cases h : s.Nonempty
  · obtain ⟨i,hi⟩:=h
    rw [if_pos ⟨i,hi⟩,Nat.card_congr (eraseChoice s i hi),Nat.card_eq_fintype_card,Fintype.card_coe,
      Finset.card_powerset,Finset.card_erase_of_mem hi]
  · rw [if_neg h]
    have empty : IsEmpty (Pick s) := ⟨fun u=>by
      have zero : u.val=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun i hi=>h ⟨i,u.property.1 hi⟩)
      have odd:=u.property.2; simp [zero] at odd⟩
    exact Nat.card_eq_zero.mpr (Or.inl empty)

end PhysicalPnp.ClauseTwoTerminal.Multiplicity
