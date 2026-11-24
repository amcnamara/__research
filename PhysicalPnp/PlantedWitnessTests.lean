import PhysicalPnp.PlantedWitness

/-! Integer-weighted positive generators yield a common deduplicated list
of actual raw counterexamples. All selected examples have positive seed
weight and respect the raw-bit bound. -/
namespace PhysicalPnp.PlantedWitness

open FixedSearch.ClockedDescription (decode)
open FixedSearch.ClockedDescription.SharedTests (misses verify)

variable {S : Type*} [Fintype S]

abbrev Ticket (weight : S → ℕ) := Σ s : S, Fin (weight s)

theorem ticket_count (weight : S → ℕ) : Fintype.card (Ticket weight) = ∑s,weight s := by
  simp [Ticket]

private theorem ticket_failures (G : Generator S) (weight : S → ℕ) (c : Word) :
    (misses (fun t : Ticket weight => G.file t.1) c).card = mass weight (misses G.file c) := by
  unfold misses mass
  rw [Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : (decode c (G.file s)).isNone <;> simp [h]

/-- Deduplication can shorten the list and retains a checked seed for every
public file. One failure per description suffices for this conclusion. -/
theorem suite (G : Generator S) (weight : S → ℕ) (nonzero : 0<∑s,weight s)
    (C : Finset Word) (m B N : ℕ) (pos : 0<B) (short : ∀c∈C,c.length≤m)
    (fits : ∀s,0<weight s → (G.file s).length≤N)
    (frequent : ∀c∈C,(∑s,weight s) ≤ B * mass weight (misses G.file c)) :
    ∃ xs : List Word, xs.Nodup ∧ xs.length≤B*(m+1) ∧
      (∀x∈xs,x.length≤N ∧ ∃s,0<weight s ∧ G.file s=x ∧ check x (G.plant s)=true) ∧
      ∀c∈C,∃x∈xs,decode c x=none := by
  classical
  haveI : Nonempty (Ticket weight) := Fintype.card_pos_iff.mp ((ticket_count weight).symm ▸ nonzero)
  obtain ⟨tests,found⟩ := FixedSearch.ClockedDescription.SharedTests.small_suite
    (fun t : Ticket weight => G.file t.1) C m B pos short (fun c hc => by
      rw [ticket_count,ticket_failures]; exact frequent c hc)
  let all := List.ofFn (fun j => G.file (tests j).1)
  refine ⟨all.dedup,List.nodup_dedup _,?_,?_,?_⟩
  · exact (List.dedup_sublist (l:=all)).length_le.trans_eq List.length_ofFn
  · intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_dedup.mp hx)
    have positive := Nat.zero_lt_of_lt (tests j).2.isLt
    exact ⟨fits _ positive,(tests j).1,positive,rfl,G.checked _⟩
  · intro c hc
    obtain ⟨j,miss⟩ := found c hc
    exact ⟨_,List.mem_dedup.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩),miss⟩

/-- The test list goes through the fixed executable whole-catalogue verifier
and bounds the original FailureRadius with the actual lengths of public files. -/
theorem radius_certificate (G : Generator S) (weight : S → ℕ) (nonzero : 0<∑s,weight s)
    (m B N : ℕ) (pos : 0<B) (fits : ∀s,0<weight s → (G.file s).length≤N)
    (frequent : ∀c : Word,c.length≤m → (∑s,weight s) ≤ B * mass weight (misses G.file c)) :
    (∃xs : List Word, xs.Nodup ∧ xs.length≤B*(m+1) ∧ verify m N xs=true) ∧
      FixedSearch.ClockedDescription.FailureRadius.radius m≤N := by
  let C := (PaddedOracle.witnesses m).toFinset
  have mem (c : Word) : c∈C ↔ c.length≤m := by simp [C,PaddedOracle.mem_witnesses]
  obtain ⟨xs,distinct,size,valid,hit⟩ := suite G weight nonzero C m B N pos
    (fun c hc => (mem c).mp hc) fits (fun c hc => frequent c ((mem c).mp hc))
  have passed : verify m N xs=true := (FixedSearch.ClockedDescription.SharedTests.verify_iff ..).mpr
    ⟨fun x hx => by
      obtain ⟨cap,s,_,_,ok⟩ := valid x hx
      exact ⟨cap,check_sat x (G.plant s) ok⟩, fun c hc => hit c ((mem c).mpr hc)⟩
  exact ⟨⟨xs,distinct,size,passed⟩,FixedSearch.ClockedDescription.SharedTests.verified_radius passed⟩

end PhysicalPnp.PlantedWitness
