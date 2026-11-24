import PhysicalPnp.ClauseSparseEliminateSweep
import PhysicalPnp.ClauseLinearProbe

/-! If every row uses each name at most once, the signed literal counts
are the two bucket sizes. Two occurrences of each sign at every site
block every sparse pivot, in every public pivot order. -/
namespace PhysicalPnp.ClauseSparseEliminate

open Std.Sat (CNF)
variable {α : Type*} [DecidableEq α]

private theorem weight_count (l : α×Bool) (c : CNF.Clause α) :
    rowCost (weight l) c = @List.count (α×Bool) instBEqOfDecidableEq l c := by
  induction c with
  | nil => rfl
  | cons v c ih =>
    by_cases eq : v=l <;> simp [rowCost,weight,eq,Ne.symm,List.count_cons] at ih ⊢ <;> omega

private theorem indicator (c : CNF.Clause α) (unique : (c.map Prod.fst).Nodup) (l : α×Bool) :
    rowCost (weight l) c = if c.contains l then 1 else 0 := by
  rw [weight_count]
  have law := List.count_eq_of_nodup (a:=l) (List.Nodup.of_map Prod.fst unique)
  by_cases mem : l∈c <;> simpa [mem] using law

theorem bucket_counts (F : CNF α) (i : α) (unique : ∀c∈F,(c.map Prod.fst).Nodup) :
    (bins i F).positive.length = occurrences F i true ∧
    (bins i F).negative.length = occurrences F i false := by
  induction F with
  | nil => exact ⟨rfl,rfl⟩
  | cons c F ih =>
    have head := unique c (.head _)
    have ⟨pos,neg⟩ := ih (fun d member => unique d (.tail _ member))
    have noBoth (p : c.contains (i,true)=true) (n : c.contains (i,false)=true) : False := by
      have eq := List.inj_on_of_nodup_map head (List.contains_iff_mem.mp p) (List.contains_iff_mem.mp n) rfl
      exact Bool.noConfusion (congrArg Prod.snd eq)
    change (insert i c (bins i F)).positive.length=0+rowCost _ c+occurrences F i true ∧
      (insert i c (bins i F)).negative.length=0+rowCost _ c+occurrences F i false
    rw [indicator c head,indicator c head]
    cases p : c.contains (i,true) <;> cases n : c.contains (i,false) <;>
      simp only [insert,p,n,pos,neg,List.length_cons,Bool.false_eq_true,if_true,if_false,Nat.zero_add]
    all_goals first | exact (noBoth p n).elim | constructor <;> first | trivial | omega

theorem step_none_of_many (F : CNF α) (proper : ClauseLinearProbe.Proper F) (i : α)
    (h : ∀b,2≤occurrences F i b) : step F i=none := by
  obtain ⟨p,n⟩ := bucket_counts F i (fun c member => (proper c member).1)
  have pos : 2≤(bins i F).positive.length := (h true).trans_eq p.symm
  have neg : 2≤(bins i F).negative.length := (h false).trans_eq n.symm
  unfold step
  cases hp : (bins i F).positive with
  | nil => simp [hp] at pos
  | cons a ps =>
    cases hn : (bins i F).negative with
    | nil => simp [hn] at neg
    | cons b ns =>
      cases ps with
      | nil => simp [hp] at pos
      | cons d ds => simp only [hp,hn,resolve]; rfl

theorem sweep_unchanged (F : CNF α) (proper : ClauseLinearProbe.Proper F)
    (h : ∀i b,2≤occurrences F i b) (us : List α) : sweep us F=⟨F,[]⟩ := by
  induction us with
  | nil => rfl
  | cons u us ih => simpa only [sweep,step_none_of_many F proper u (h u)] using ih

end PhysicalPnp.ClauseSparseEliminate
