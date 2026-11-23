import PhysicalPnp.ClauseWalshCliqueCoordinates

/-! The check count and the target repair budget both equal the number of
clauses in the complete OR example. -/

namespace PhysicalPnp.ClauseWalshClique

open IsingPatchNetwork (Increasing)
open ClauseWalsh (Term Terms parity table coeff raw)
open ClauseParityEnergy (baseline)
open Std.Sat (CNF)
open private four four_coeff expanded from PhysicalPnp.ClauseWalshClique

theorem edge_count (n : ℕ) : 2*Fintype.card (Increasing n)=n*(n-1) := by
  have h := IsingPatchNetwork.cable_count n
  simp only [IsingPatchNetwork.Cable,Fintype.card_prod,Fintype.card_fin,Finset.offDiag_card,
    Finset.card_univ] at h
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem clauses (n : ℕ) : (formula n).length=Fintype.card (Increasing n) := by simp [formula,edges]

theorem row_count (hn : 2≤n) : (rows n).length=Fintype.card (Increasing (n+1)) := by
  let emb : Increasing (n+1)↪Finset (Fin n) := ⟨support,support_injective⟩
  have eq : (rows n).toFinset=Finset.univ.map emb := by
    ext s
    simp [named hn,emb]
  have sub : (rows n).Sublist ((table (formula n)).map Prod.fst) :=
    List.Sublist.map _ List.filter_sublist
  have nd := sub.nodup (ClauseWalsh.distinct_supports (formula n))
  rw [←List.toFinset_card_of_nodup nd,eq,Finset.card_map,Finset.card_univ]

theorem checks_eq (hn : 2≤n) : (ParityBasis.compile (rows n)).checks=(formula n).length := by
  have rank := ParityBasis.rank_eq_of_singletons (rows n) (fun i=>(row_iff hn _).2 (.inl ⟨i,rfl⟩))
  rw [ParityBasis.checks_eq,rank,row_count hn,clauses]
  have h := edge_count n
  have h' := edge_count (n+1)
  rw [Nat.mul_sub,Nat.mul_one] at h
  simp only [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul] at h'
  omega

private theorem positive_coeffs (hn : 2≤n) (p : Term n) (mem : p∈table (formula n)) : 0≤p.2 := by
  have eq := ((ClauseWalsh.table_mem _ _ _).mp mem).1
  rw [expanded hn] at eq
  have c := four_coeff (edges n) p.1
  change ClauseEnergyPolynomial.coeff ((edges n).flatMap four) p.1=_ at c
  omega

private theorem baseline_of_positive (ts : Terms n) (pos : ∀ p∈ts,0≤p.2) :
    baseline ts=2*coeff ts ∅-ClauseWalsh.evaluate (fun _=>false) ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨s,c⟩ := p
    have h := pos (s,c) List.mem_cons_self
    have tail := ih (fun t ht=>pos t (List.mem_cons_of_mem _ ht))
    have sign : ClauseWalsh.character s (fun _=>false)=1 := by simp [ClauseWalsh.character,parity]
    change (if s=∅ then c else -|c|)+baseline ts=2*((if s=∅ then c else 0)+coeff ts ∅)-_
    rw [tail,ClauseWalsh.evaluate_cons,sign,abs_of_nonneg h]
    by_cases eq : s=∅ <;> simp [eq] <;> ring

private theorem constant (hn : 2≤n) : coeff (table (formula n)) ∅=(formula n).length := by
  change ClauseEnergyPolynomial.coeff (ClauseEnergyPolynomial.collect (raw (formula n))) ∅=_
  rw [ClauseEnergyPolynomial.collect_coeff,expanded hn]
  have h (es : List (Increasing n)) : (es.flatMap four |>.map Prod.fst).count ∅=es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [four,ih,List.count_cons,add_comm]
  change coeff ((edges n).flatMap four) ∅=_
  rw [four_coeff,h]
  simp [formula]

theorem baseline_eq (hn : 2≤n) : baseline (table (formula n))= -2*((formula n).length:ℤ) := by
  rw [baseline_of_positive _ (positive_coeffs hn),constant hn,ClauseWalsh.table_exact]
  have energy : EqualityChainCut.violations (formula n) (fun _=>false)=(formula n).length := by
    have bad (c : CNF.Clause (Fin n)) (mem : c∈formula n) : (!c.eval (fun _=>false))=true := by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
      rfl
    rw [EqualityChainCut.violations,List.filter_eq_self.mpr bad]
  rw [energy,ClauseWalsh.scale,width hn]
  ring

theorem budget_eq (hn : 2≤n) : ClauseParityBudget.budget (formula n)=(formula n).length := by
  rw [ClauseParityBudget.budget,baseline_eq hn]
  omega

end PhysicalPnp.ClauseWalshClique
