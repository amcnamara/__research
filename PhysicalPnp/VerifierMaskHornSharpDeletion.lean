import PhysicalPnp.VerifierMaskHornSharp
import PhysicalPnp.VerifierMaskHornRecoveryResidual
import PhysicalPnp.VerifierMaskHornGraphExcess

/-! Each surviving Z name must have positive orientation. Its duplicate
negative occurrences would otherwise already contribute two positives in
its guard row. The single wide row permits at most one such survivor. -/
namespace PhysicalPnp.VerifierMaskHornSharp

open Std.Sat
open VerifierMaskHornRecovery (HornAfter)
open VerifierMaskHornGraph (excess dropped dropped_horn dropped_card Covers edges cover_decode modelCover model_cover)

private theorem wide_mem (m : ℕ) : wide m∈formula m :=
  List.mem_append_left _ (List.mem_cons_self ..)

private theorem guard_mem (m : ℕ) (i : Fin (m+1)) (h : i∈sites m) : guardRow i∈formula m :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,h,rfl⟩))

theorem forced_orientation (m : ℕ) (D : Finset (Fin (m+1))) (o : Fin (m+1)→Bool)
    (good : HornAfter (formula m) D o) (i : Fin (m+1)) (hi : i∈sites m) (kept : i∉D) : o i=true := by
  have row := good _ (guard_mem m i hi)
  cases bit : o i with
  | true => rfl
  | false =>
    simp [guardRow,List.countP_cons,bit,kept] at row
    omega

theorem surviving (m : ℕ) (D : Finset (Fin (m+1))) (o : Fin (m+1)→Bool)
    (good : HornAfter (formula m) D o) : ((sites m).toFinset \ D).card≤1 := by
  let f := fun l : Fin (m+1) × Bool=>decide (l.1∉D) && (l.2 == o l.1)
  have h : (wide m).countP f≤1 := good _ (wide_mem m)
  have count : (wide m).countP f=((sites m).toFinset \ D).card := by
    rw [wide,List.countP_map]
    calc
      _ = (sites m).countP (fun i=>decide (i∉D)) := by
        apply List.countP_congr
        intro i hi
        by_cases hd:i∈D
        · simp [f,hd]
        · simp [f,hd,forced_orientation m D o good i hi hd]
      _ = _ := by
        rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((sites_nodup m).filter _)]
        congr 1
        ext i
        simp
  rwa [←count]

theorem deletions_lower (m : ℕ) (D : Finset (Fin (m+1))) (o : Fin (m+1)→Bool)
    (good : HornAfter (formula m) D o) : m-1≤D.card := by
  have limit := surviving m D o good
  have sizes := Finset.card_sdiff_add_card_inter (sites m).toFinset D
  rw [List.toFinset_card_of_nodup (sites_nodup m),sites_length] at sizes
  have le := Finset.card_le_card (Finset.inter_subset_right (s₁:=(sites m).toFinset) (s₂:=D))
  omega

theorem excess_eq (m : ℕ) : excess (formula m) (fun _=>true)=m-1 := by
  have rows : (formula m).map (fun c=>c.countP (fun l=>l.2 == true)-1) =
      ((formula m).map positives).map (fun t=>t-1) := by simp [List.map_map,Function.comp_def,positives]
  unfold excess
  rw [rows,counts]
  simp

def deletion (m : ℕ) := dropped (formula m) (fun _=>true)

theorem deletions_exact (m : ℕ) : HornAfter (formula m) (deletion m) (fun _=>true) ∧
    (deletion m).card=m-1 := by
  have good : HornAfter (formula m) (deletion m) (fun _=>true) := dropped_horn (formula m) (fun _=>true)
  exact ⟨good,Nat.le_antisymm ((dropped_card ..).trans_eq (excess_eq m)) (deletions_lower m (deletion m) (fun _=>true) good)⟩

theorem deletion_budget (m k : ℕ) :
    (∃ D o,D.card≤k ∧ HornAfter (formula m) D o) ↔ m-1≤k := by
  constructor
  · rintro ⟨D,o,small,good⟩
    exact (deletions_lower m D o good).trans small
  · intro bound
    exact ⟨deletion m,_,(deletions_exact m).2.le.trans bound,(deletions_exact m).1⟩

/-- For the actual signed-occurrence graph the minimum integral cover is
the size of the built-in matching plus exactly m−1. -/
theorem signed_budget (m k : ℕ) :
    (∃C,Covers (edges (formula m)) C ∧ C.card≤m+1+k) ↔ m-1≤k := by
  constructor
  · rintro ⟨C,h,small⟩
    obtain ⟨count,good⟩:=cover_decode _ _ h
    have lower:=deletions_lower m _ _ good
    omega
  · intro bound
    have cover:=model_cover (formula m) (fun _=>true)
    exact ⟨_,cover.1,cover.2.trans (Nat.add_le_add_left ((excess_eq m).le.trans bound) _)⟩

end PhysicalPnp.VerifierMaskHornSharp
