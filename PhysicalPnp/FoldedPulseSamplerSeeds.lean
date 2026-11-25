import PhysicalPnp.FoldedPulseWaveWitness

/-! A conditional discrete consequence of sampling good position bins.
If a finite uniform seed sampler succeeds on one third of the seeds on
every satisfiable file of a length, a common short list of seeds works
on all the files at that length. The list is length-dependent advice. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Sampler

private theorem list_count {S : Type*} [Fintype S] [DecidableEq S] (bad : Finset S) (k : ℕ) :
    (Finset.univ.filter (fun t : Fin k → S => ∀ j, t j ∈ bad)).card = bad.card^k := by
  classical
  let e : {t : Fin k → S // ∀ j, t j ∈ bad} ≃ (Fin k → ↥bad) :=
    ⟨fun t j => ⟨t.val j,t.property j⟩, fun t => ⟨fun j => (t j).val,fun j => (t j).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [←Fintype.card_subtype]
  simpa using Fintype.card_congr e

theorem common_seeds {I S : Type*} [Fintype I] [Fintype S] [Nonempty S] (bad : I → Finset S)
    (success : ∀ i, 3*(bad i).card ≤ 2*Fintype.card S) {k : ℕ}
    (room : Fintype.card I*2^k < 3^k) :
    ∃ t : Fin k → S, ∀ i, ∃ j, t j ∉ bad i := by
  classical
  let missed (i : I) := Finset.univ.filter (fun t : Fin k → S => ∀ j, t j ∈ bad i)
  let failures := Finset.univ.biUnion missed
  have per (i : I) : (missed i).card*3^k ≤ (2*Fintype.card S)^k := by
    rw [show (missed i).card = _ from list_count (bad i) k,←mul_pow,mul_comm (bad i).card]
    exact Nat.pow_le_pow_left (success i) k
  have cap : failures.card*3^k < (Fintype.card S)^k*3^k := calc
    _ ≤ (∑ i, (missed i).card)*3^k := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i, (missed i).card*3^k := Finset.sum_mul ..
    _ ≤ ∑ _ : I, (2*Fintype.card S)^k := Finset.sum_le_sum (fun i _ => per i)
    _ = (Fintype.card I*2^k)*(Fintype.card S)^k := by simp [mul_pow,Nat.mul_assoc]
    _ < 3^k*(Fintype.card S)^k := Nat.mul_lt_mul_of_pos_right room (pow_pos Fintype.card_pos _)
    _ = _ := Nat.mul_comm _ _
  have small : failures.card < (Finset.univ : Finset (Fin k → S)).card := by
    simpa using (Nat.lt_of_mul_lt_mul_right cap)
  obtain ⟨t,_,outside⟩ := Finset.exists_mem_not_mem_of_card_lt_card small
  refine ⟨t,fun i => ?_⟩
  by_contra! never
  exact outside (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,never⟩⟩)

private theorem enough (L : ℕ) : 2^L * 2^(2*(L+1)) < (3:ℕ)^(2*(L+1)) := by
  have two : (2:ℕ)^(2*(L+1)) = 4^L*4 := by rw [pow_mul,pow_succ]; norm_num
  have three : (3:ℕ)^(2*(L+1)) = 9^L*9 := by rw [pow_mul,pow_succ]; norm_num
  rw [two,three]
  have base : (2:ℕ)^L * 4^L ≤ 9^L := by rw [←mul_pow]; exact Nat.pow_le_pow_left (by decide) L
  have positive : 0 < (9:ℕ)^L := by positivity
  nlinarith only [base,positive]

/-- The finite sampler is an additional hypothesis. All its suggested
bins are checked against the original loaded clauses, including on NO. -/
theorem advice {S : Type*} [Fintype S] [Nonempty S] (L : ℕ) (sample : Word → S → ℕ)
    (hits : ∀ x : Fin L → Bool, let w := List.ofFn x
      HistoryCNF.BinarySAT w →
      3*(Finset.univ.filter (fun r : S => checkBin w (sample w r) = false)).card ≤ 2*Fintype.card S) :
    ∃ t : Fin (2*(L+1)) → S, ∀ x : Fin L → Bool, let w := List.ofFn x
      (∃ j, checkBin w (sample w (t j)) = true) ↔ HistoryCNF.BinarySAT w := by
  classical
  let bad (x : Fin L → Bool) : Finset S := if HistoryCNF.BinarySAT (List.ofFn x)
    then Finset.univ.filter (fun r => checkBin (List.ofFn x) (sample (List.ofFn x) r) = false) else ∅
  have bound (x) : 3*(bad x).card ≤ 2*Fintype.card S := by
    by_cases h : HistoryCNF.BinarySAT (List.ofFn x)
    · simpa [bad,h] using hits x h
    · simp [bad,h]
  obtain ⟨t,cover⟩ := common_seeds bad bound (k:=2*(L+1)) (by simpa using enough L)
  refine ⟨t,fun x => ⟨fun ⟨j,h⟩ => check_sound _ _ h,fun h => ?_⟩⟩
  obtain ⟨j,miss⟩ := cover x
  exact ⟨j,by simpa [bad,h] using miss⟩

end PhysicalPnp.FoldedSAT.Pulse.Sampler
