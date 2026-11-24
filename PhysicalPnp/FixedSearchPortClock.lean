import PhysicalPnp.FixedSearchPortBudget

/-! A successful port-metered experiment covers its own first successful
stage number. Together with the polynomial upper compiler this identifies
the two superpolynomial obstructions in both directions. -/
namespace PhysicalPnp.FixedSearch.PhysicalRace

private theorem positive_seek (f : α→Option Word × ℕ) (xs : List α) (nonempty : xs≠[])
    (paid : ∀z∈xs,0<(f z).2) : 0<(Work.seek f xs).2 := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    have first := paid a (by simp)
    cases h : (f a).1 <;> simp [Work.seek,h] <;> omega

private theorem index_of_hit (f : ℕ→Option Word × ℕ) (xs : List ℕ)
    (paid : ∀z∈xs,0<(f z).2) (hit : (Work.seek f xs).1.isSome=true) :
    ∃(k : ℕ) (hk : k<xs.length), (f xs[k]).1.isSome=true ∧ k<(Work.seek f xs).2 := by
  induction xs with
  | nil => simp [Work.seek] at hit
  | cons a rest ih =>
    have first := paid a (by simp)
    cases v : (f a).1 with
    | some w => exact ⟨0,by simp,by simp [v],by simpa [Work.seek,v] using first⟩
    | none =>
      have tail : (Work.seek f rest).1.isSome=true := by simpa [Work.seek,v] using hit
      obtain ⟨j,small,yes,cost⟩ := ih (fun z hz=>paid z (by simp [hz])) tail
      refine ⟨j+1,by simpa using small,yes,?_⟩
      simp only [Work.seek,v]
      omega

private theorem zero_queries {x : Word} {p : SpectralRawFormula.Packed}
    (parsed : SpectralRawFormula.parse x=some p) (empty : p.names.length=0) (f g : Word→Bool) :
    trial f x=trial g x := by
  have isNil : List.finRange p.names.length=[] := List.eq_nil_of_length_eq_zero (by simpa using empty)
  simp [trial,parsed,isNil,choose]

/-- The number of port slots already paid for bounds a stage by which
the ordinary search hits. A satisfiable file with no names hits at stage
zero even though it requires no calls to the physical processor. -/
theorem timely_hit (ok : e+s≤239) (b : Bench e s) (x : Word) (t : ℕ)
    (hit : (record b t x).1.isSome=true) : (search (record b t x).2 x).isSome=true := by
  have ordinary : (search t x).isSome=true := by simpa only [record,measure_agrees portCost ok] using hit
  obtain ⟨u,_,stageHit⟩ := (search_hits t x).mp ordinary
  obtain ⟨i,_,candidate⟩ := (stage_hits u x).mp stageHit
  cases parsed : SpectralRawFormula.parse x with
  | none => simp [trial,parsed] at candidate
  | some p =>
    by_cases empty : p.names.length=0
    · have atZero := zero_queries parsed empty (Program.answer (catalog 0) 0) (Program.answer (catalog i) u)
      exact (search_hits _ x).mpr ⟨0,Nat.zero_le _,(stage_hits 0 x).mpr
        ⟨0,le_rfl,by rw [atZero]; exact candidate⟩⟩
    · let runStage (v : ℕ) := Work.seek (fun j=>attemptAt portCost b j v x) (List.range (v+1))
      have positive (v : ℕ) : 0<(runStage v).2 := by
        apply positive_seek _ _ (by simp)
        intro j _
        simp only [attemptAt,parsed]
        apply Nat.mul_pos (Nat.pos_of_ne_zero empty)
        unfold portCost
        rw [history_square]
        exact Nat.mul_pos (by decide : 0<956) (Nat.add_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
      obtain ⟨k,small,found,charged⟩ := index_of_hit runStage (List.range (t+1)) (fun v _=>positive v) hit
      rw [List.getElem_range small] at found
      have same (j v : ℕ) : ask b j v=Program.answer (catalog j) v := funext (ask_eq ok b j v)
      have early : (stage k x).isSome=true := by
        simpa only [runStage,Work.seek_result,attemptAt,same,stage] using found
      exact (search_hits _ x).mpr ⟨k,charged.le,early⟩

/-- For this protocol the port-record obstruction and the fixed-search
stage obstruction are equivalent. The reverse direction works for every
allowed fault history, and includes the full initialization record. -/
theorem stage_iff_ports (ok : e+s≤239) :
    (∀p : Polynomial ℕ, ∃x : Word,HistoryCNF.BinarySAT x ∧ search (p.eval x.length) x=none) ↔
    (∀r : Polynomial ℕ, ∃x : Word,HistoryCNF.BinarySAT x ∧ ∀b : Bench e s, ∀t : ℕ,
      (record b t x).1.isSome=true → r.eval x.length < (record b t x).2) := by
  constructor
  · intro stageMiss r
    obtain ⟨x,yes,miss⟩ := stageMiss r
    refine ⟨x,yes,fun b t found=>?_⟩
    by_contra! affordable
    have catches := persistent affordable x (timely_hit ok b x t found)
    simp [miss] at catches
  · intro costly p
    obtain ⟨x,yes,high⟩ := costly (costPolynomial p)
    refine ⟨x,yes,?_⟩
    cases result : search (p.eval x.length) x with
    | none => rfl
    | some w =>
      let b := clean e s
      have found : (record b (p.eval x.length) x).1.isSome=true := by
        simp only [record,measure_agrees portCost ok,result,Option.isSome_some]
      have impossible := high b _ found
      rw [cost_eval] at impossible
      exact False.elim ((Nat.not_lt.mpr (record_bound ..)) impossible)

end PhysicalPnp.FixedSearch.PhysicalRace
