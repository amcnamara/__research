import PhysicalPnp.ClauseBalancedPadCounts

/-! A single uniform pin has an absolute mean equal to one eighth of the
number of proper ternary clauses whenever that site's signed occurrences
balance. A further regular plane per site raises both signed counts by two
without changing this equality. -/
namespace PhysicalPnp.ClauseBalancedPad

open LocalReferenceSpin (Formula)
open ClauseLinearProbe (Proper Linear)
open ClauseProductMean (clause bitMass mean)
open ClauseSparseEliminate (occurrences)
open ClauseThermalPort (pinned)
open Std.Sat (CNF)

private theorem fair_row (c : CNF.Clause (Fin n)) (shape : (c.map Prod.fst).Nodup ∧ c.length=3) :
    clause c (fun _=>1/2)=1/8 := by
  rw [ClauseProductMean.clause_distinct _ _ shape.1]
  have eq : c.map (fun l=>bitMass (1/2) (!l.2))=c.map (fun _=>1/2) := by
    apply List.map_congr_left
    rintro ⟨i,b⟩ _
    cases b <;> norm_num [bitMass]
  rw [eq,List.map_const',List.prod_replicate,shape.2]
  norm_num

theorem fair_mean (F : Formula n) (p : Proper F) : mean F (fun _=>1/2)=F.length/8 := by
  have eq : F.map (fun c=>clause c (fun _=>1/2))=F.map (fun _=>1/8) :=
    List.map_congr_left (fun c hc=>fair_row c (p c hc))
  rw [mean,eq,List.map_const',List.sum_replicate,nsmul_eq_mul]
  ring

theorem balanced_reading (F : Formula n) (p : Proper F) (i : Fin n)
    (same : occurrences F i false=occurrences F i true) (b : Bool) : mean F (pinned i b)=F.length/8 := by
  have update (s : Bool) : Function.update (fun _ : Fin n=>(1/2:ℚ)) i (if s then 1 else 0)=pinned i s := by
    funext j
    by_cases eq : j=i
    · subst j; simp [pinned]
    · simp [pinned,Function.update_of_ne eq,eq]
  have splitMean := ClauseProductMean.mean_affine F (fun _=>1/2) i
  rw [show Function.update (fun _ : Fin n=>(1/2:ℚ)) i 0=pinned i false from update false,
      show Function.update (fun _ : Fin n=>(1/2:ℚ)) i 1=pinned i true from update true,fair_mean F p] at splitMean
  have level := (ClauseThermalPort.neutral_iff F p i).mpr same.symm
  cases b <;> linarith

theorem reading (F : Formula n) (p : Proper F) (v : Fin (sites F)) (b : Bool) :
    mean (formula F) (pinned v b)=(formula F).length/8 :=
  balanced_reading _ (proper F p) v (balanced F v) b

def regular (F : Formula n) := ClauseRegularPad.formula (formula F)

theorem regular_model_iff (F : Formula n) : (∃y,(regular F).eval y=true) ↔ ∃x,F.eval x=true :=
  (ClauseRegularPad.model_iff _).trans (model_iff F)

theorem regular_lift (F : Formula n) (x : Fin n→Bool) :
    (regular F).eval (ClauseRegularPad.lift (lift F x))=F.eval x :=
  (ClauseRegularPad.lift_eval _ _).trans (lift_eval F x)

theorem regular_proper (F : Formula n) (p : Proper F) : Proper (regular F) := ClauseRegularPad.proper _ (proper F p)
theorem regular_linear (F : Formula n) (l : Linear F) : Linear (regular F) := ClauseRegularPad.linear _ (linear F l)

theorem regular_many (F : Formula n) (v : Fin (ClauseRegularPad.sites (sites F))) (b : Bool) :
    2≤occurrences (regular F) v b := ClauseRegularPad.each_sign _ v b

theorem regular_balanced (F : Formula n) (v : Fin (ClauseRegularPad.sites (sites F))) :
    occurrences (regular F) v false=occurrences (regular F) v true := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (ClauseRegularPad.index (sites F)).surjective v
  change occurrences (ClauseRegularPad.formula (formula F)) (ClauseRegularPad.mount i j) false=
    occurrences (ClauseRegularPad.formula (formula F)) (ClauseRegularPad.mount i j) true
  rw [ClauseRegularPad.signed_site,ClauseRegularPad.signed_site,balanced F i]

theorem regular_reading (F : Formula n) (p : Proper F) (v : Fin (ClauseRegularPad.sites (sites F))) (b : Bool) :
    mean (regular F) (pinned v b)=(regular F).length/8 :=
  balanced_reading _ (regular_proper F p) v (regular_balanced F v) b

theorem regular_resources (F : Formula n) : ClauseRegularPad.sites (sites F)=9*(n+7*width F) ∧
    (regular F).length=F.length+12*n+89*width F ∧
    LocalCNF.records (regular F)=LocalCNF.records F+48*n+356*width F := by
  obtain ⟨names,rows,cost⟩ := resources F
  constructor
  · simp [ClauseRegularPad.sites,names,Nat.mul_comm]
  rw [regular,ClauseRegularPad.clause_count,ClauseRegularPad.record_count,rows,cost,names]
  omega

end PhysicalPnp.ClauseBalancedPad
