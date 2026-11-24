import PhysicalPnp.ClauseFrontierAffineEveryOrder

/-! Both bounds apply to the same formula returned by the raw dense parser.
Every variable order on its actual coordinates inherits the prefix lower
bound. Source spelling and the order used for renumbering are unrestricted. -/
namespace PhysicalPnp.ClauseFrontierAffine.Clique

open ClauseFrontierOrder
open ClauseLocalAffine (Bits)
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)

private theorem renamed_decision (e : Fin n ≃ Fin k) (F : Formula n) (U : Finset (Fin n)) (x y : Bits k) :
    decision (F.relabel e) (U.map e.toEmbedding) x y=decision F U (x∘e) (y∘e) := by
  rw [decision,CNF.eval_relabel,decision]; congr 1; funext i; simp [mix]

/-- This version also accounts for the renumbering chosen by the raw parser. -/
theorem every_renaming (m : ℕ) (e : Fin (sites m) ≃ Fin k) (order : Equiv.Perm (Fin k)) :
    ∃t≤k, let F:=(formula m true).relabel e
      let U:=inspected order t
      2^(m+1)≤(rowFrontier F U).card ∧ 2^(m+1)≤(residualFrontier F U).card ∧
        2^(m+1)≤(executed F (keys order t)).length := by
  obtain rfl : sites m=k := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  obtain ⟨t,h,half⟩ := Parity.middle (m+2) (order.trans e.symm)
  let U := inspected (order.trans e.symm) t
  have cut : U.map e.toEmbedding=inspected order t := by
    ext i; simp [U,inspected]
  obtain ⟨tag,seed,yes,only⟩ := marked_suffixes m U half
  let F := (formula m true).relabel e
  let shift := fun u=>seed u ∘ e.symm
  have eval (x : Bits _) (u : Bits (m+2)) :
      decision F (inspected order t) x (shift u)=decision (formula m true) U (x∘e) (seed u) := by
    rw [←cut,renamed_decision]; simp [shift,Function.comp_assoc]
  have valid (u : Bits (m+2)) : decision F (inspected order t) (shift u) (shift u)=true := by
    rw [eval]; simpa [shift,Function.comp_assoc] using yes u
  have unique (x : Bits _) (u v : Bits (m+2)) (eq : tag u=tag v)
      (hu : decision F (inspected order t) x (shift u)=true)
      (hv : decision F (inspected order t) x (shift v)=true) : u=v :=
    only (x∘e) u v eq ((eval ..).symm.trans hu) ((eval ..).symm.trans hv)
  obtain ⟨rows,semantic⟩ := colored_frontiers m F _ tag shift valid unique
  refine ⟨t,h,rows,semantic,colored_execution m F (keys order t) (keys_nodup ..) tag shift ?_ ?_⟩
  · rwa [keys_set]
  · rwa [keys_set]

theorem full (m : ℕ) (ans : Bool) : ClauseOccurrenceQuotient.Full (formula m ans) := by
  have existsRow (e : Parity.Edge (sources m)) :
      (Parity.group e).row false false∈formula m ans := List.mem_append_left _
        (Parity.row_mem.mpr ⟨e,false,false,rfl⟩)
  intro j; obtain ⟨vertex,rfl⟩ := (Parity.number _).surjective j
  rcases vertex with i|e
  · let j := if i=a m then b m else a m
    have ne : i≠j := by
      by_cases eq : i=a m
      · simpa [j,eq] using a_ne_b m
      · simp [j,eq]
    refine ⟨_,existsRow (Parity.pair i j ne),?_⟩
    change Parity.data i∈[Parity.data (Parity.pair i j ne).val.1,Parity.data (Parity.pair i j ne).val.2,_]
    by_cases less : i<j <;> simp [Parity.pair,less]
  · exact ⟨_,existsRow e,by simp [Parity.group,ClauseOverlapLadder.Group.row,Parity.parity]⟩

/-- The physical file consists of four ternary rows per XOR report plus nine
four-name clauses, in either sign programming. -/
theorem shape (m : ℕ) (ans : Bool) :
    (formula m ans).length=4*Fintype.card (Parity.Edge (sources m))+9 ∧
    LocalCNF.records (formula m ans)=16*Fintype.card (Parity.Edge (sources m))+45 := by
  have len : (nonlinearRows m ans).length=9 := by
    rw [nonlinearRows,List.length_map]; cases ans <;> decide +kernel
  have every (cl : CNF.Clause (Fin (sites m))) (h : cl∈nonlinearRows m ans) : cl.length=4 := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h; simp [row]
  have rows : LocalCNF.records (nonlinearRows m ans)=5*(nonlinearRows m ans).length := by
    have eq : (nonlinearRows m ans).map (fun cl=>1+cl.length)=(nonlinearRows m ans).map (fun _=>5) :=
      List.map_congr_left (fun cl h=>by rw [every cl h])
    simp [LocalCNF.records,eq,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  have join (a b : Formula (sites m)) : LocalCNF.records (a++b)=LocalCNF.records a+LocalCNF.records b := by
    simp [LocalCNF.records,List.map_append,List.sum_append]
  constructor
  · rw [formula,List.length_append,Parity.clause_count,len]
  · rw [formula,join,Parity.records,rows,len]

theorem raw_budget (m : ℕ) (ans : Bool) (f : Fin (sites m) ↪ ℕ) (w : Word)
    (source : HistoryCNF.parse w=some ((formula m ans).relabel f)) :
    ∃p,SpectralRawFormula.parse w=some p ∧
      (Work.evaluate p.formula).gaussianCalls≤5 ∧ (Work.evaluate p.formula).result.tested≤16 ∧
      (Work.evaluate p.formula).searchWork≤Work.budget (sites m)
        (8*(4*Fintype.card (Parity.Edge (sources m))+9)) 4 (16*Fintype.card (Parity.Edge (sources m))+45) ∧
      (ans=true → ∀order : Equiv.Perm (Fin p.names.length),∃t≤p.names.length,
        2^(m+1)≤(executed p.formula (keys order t)).length) := by
  let F := formula m ans
  let p := SpectralRawFormula.pack (F.relabel f)
  obtain ⟨e,eq,_⟩ := ClauseOccurrenceQuotient.packing_names F (full m ans) f
  have seen : (exposed p.formula).length≤4 := eq ▸ exposed_count m ans e.toEmbedding
  have same : p.names.length=sites m := by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have rowSize : p.formula.length=4*Fintype.card (Parity.Edge (sources m))+9 := by
    rw [←eq]; exact (List.length_map ..).trans (shape m ans).1
  have recSize : LocalCNF.records p.formula=16*Fintype.card (Parity.Edge (sources m))+45 := by
    rw [←eq,LocalCNF.records_relabel]; exact (shape m ans).2
  have eSize := (constraints_size p.formula).trans (Nat.mul_le_mul_left 8 rowSize.le)
  obtain ⟨calls,_,work⟩ := Work.search_budget p.formula (constraints p.formula) (exposed p.formula)
  refine ⟨p,by simp [SpectralRawFormula.parse,source,p,F],calls.trans (Nat.add_le_add_right seen 1),?_,
    work.trans ((Work.budget_mono _ eSize seen recSize.le).trans_eq (by rw [same])),?_⟩
  · rw [Work.evaluate_value]; exact (exposed_budget _).trans (Nat.pow_le_pow_right (by decide) seen)
  · rintro rfl order
    obtain ⟨t,le_,_,_,lower⟩ := every_renaming m e order
    exact ⟨t,le_,by rw [←eq]; exact lower⟩

end PhysicalPnp.ClauseFrontierAffine.Clique
