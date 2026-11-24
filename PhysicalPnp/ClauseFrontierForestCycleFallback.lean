import PhysicalPnp.ClauseFrontierForestCycle
import PhysicalPnp.ClauseFrontierForestSearch
import PhysicalPnp.ClauseFrontierAffineMixed
import PhysicalPnp.ClauseOccurrenceQuotientPacking

/-! On a fully exposed, unsatisfiable formula of wide rows the projected
affine fallback checks every assignment. These conditions survive dense
renumbering and arbitrary reordering of the bank clauses. -/
namespace PhysicalPnp.ClauseFrontierForestCycle

open Std.Sat
open ClauseFrontierAffine (Data constraints residual exposed Kernel gaussian directions span scan projected)
open ClauseFrontierFlatCount (failureCount)
open ClauseLocalAffine (Bits)
open ClauseLocalBlocks (scope)
open LocalReferenceSpin (Formula)
open ClauseOccurrenceQuotient (Full)

def Wide (F : Formula n) := ∀c∈F,3<(scope c).card

theorem wide_parts {F : Formula n} (wide : Wide F) : constraints F=[] ∧ residual F=F := by
  have empty : ClauseLocalBlocks.groups F=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro B mem
    obtain ⟨s,key,small,_⟩:=(ClauseLocalBlocks.group_mem _ _).mp mem
    obtain ⟨c,hc,rfl⟩:=(ClauseLocalBlocks.key_mem _ _).mp key
    exact (not_lt_of_ge small) (wide c hc)
  refine ⟨by simp [constraints,empty,ClauseLocalAffine.equations],?_⟩
  simpa only [List.nil_append] using ClauseFrontierAffine.residual_append [] F
    (by simp [ClauseLocalBlocks.Narrow]) (by simp [ClauseLocalBlocks.ByScopeAffine,ClauseLocalBlocks.fiber,
      ClauseLocalAffine.Closed]) wide

theorem scan_exhaustive (F : Formula n) (no : ∀x,F.eval x=false) (gs : List (Data n)) (x : Data n) :
    (scan F gs x).result=none ∧ (scan F gs x).tested=2^gs.length := by
  induction gs generalizing x with
  | nil=>simp [scan,no]
  | cons g gs ih=>
    simp [scan,(ih x).1,(ih x).2,(ih (ClauseFrontierAffine.plus x g)).1,
      (ih (ClauseFrontierAffine.plus x g)).2,pow_succ]
    omega

/-- Every original assignment has a unique leaf in this projected chart. -/
theorem empty_chart (keys : List (Fin n)) (all_ : ∀i,i∈keys) :
    2^(directions [] keys).length=2^n := by
  let xs := span (directions [] keys)
  have nd : xs.Nodup := (ClauseFrontierAffine.basis [] keys (fun _ _ i h=>(h (all_ i)).elim)).1
  have cover (x : Data n) : x∈xs := ((ClauseFrontierAffine.basis [] keys
    (fun _ _ i h=>(h (all_ i)).elim)).2 x).mpr (by simp [Kernel])
  let words : List (Bits n) := xs.map Vector.get
  have distinct : words.Nodup := nd.map (fun a b eq=>by
    apply Vector.ext; intro i hi; exact congrFun eq ⟨i,hi⟩)
  have total : words.toFinset=Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro v
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨Vector.ofFn v,cover _,by funext i; exact Vector.getElem_ofFn ..⟩)
  calc
    _ = words.length := by simp [words,xs]
    _ = words.toFinset.card := (List.toFinset_card_of_nodup distinct).symm
    _ = 2^n := by simp [total,Bits]

theorem exhaustive {F : Formula n} (wide : Wide F) (full : Full F) (no : ∀x,F.eval x=false) :
    (projected F).result=none ∧ (projected F).tested=2^n := by
  obtain ⟨empty,res⟩:=wide_parts wide
  obtain ⟨origin,fit⟩:=ClauseFrontierAffine.gaussian_complete
    (es:=([] : List (ClauseLocalAffine.Equation n))) (x:=fun _=>false) (by simp [ClauseLocalAffine.Satisfies])
  have keys (i : Fin n) : i∈exposed F := by
    simpa only [exposed,res,List.mem_dedup,List.mem_flatMap] using full i
  simp only [projected,empty,fit,ClauseLocalAffine.lhs,List.map_nil]
  exact ⟨(scan_exhaustive _ no _ origin).1,(scan_exhaustive _ no _ origin).2.trans (empty_chart _ keys)⟩

private theorem names (l : Label n) :
    (row l).map Prod.fst=(List.finRange 3).map (addr n) ++ [data l.2.1] := by
  simp [row,List.map_map,Function.comp_def]

theorem width_four (l : Label n) : (scope (row l)).card=4 := by
  have inj : Function.Injective (addr n) := fun _ _ eq=>Sum.inl.inj ((numbering n).injective eq)
  have diff (i : Fin 3) : addr n i≠data l.2.1 := fun eq=>Sum.noConfusion ((numbering n).injective eq)
  have nd : ((row l).map Prod.fst).Nodup := by
    rw [names,List.nodup_append]
    exact ⟨(List.nodup_finRange _).map inj,by simp,by
      intro z hz test; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz; exact diff i (List.mem_singleton.mp test)⟩
  rw [scope,List.toFinset_card_of_nodup nd,names]
  simp

theorem all_wide (n : ℕ) : Wide (formula n) := by
  intro c hc; obtain ⟨l,_,rfl⟩:=List.mem_map.mp hc
  rw [width_four]; decide

theorem full (n : ℕ) : Full (formula n) := by
  intro z
  obtain ⟨side,rfl⟩:=(numbering n).surjective z
  cases side with
  | inl i=>
    let l : Label n := (fun _=>false,0,false)
    refine ⟨row l,row_mem l,?_⟩
    rw [names]; exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  | inr i=>
    let l : Label n := (fun _=>false,i,false)
    exact ⟨row l,row_mem l,by rw [names]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩

theorem fallback_exact (n : ℕ) : (projected (formula n)).result=none ∧
    (projected (formula n)).tested=2^(sites n) := exhaustive (all_wide n) (full n) (unsat n)

/-- Conditions transported through arbitrary clause orders and dense index
bijections. The finite graph obstruction is a property of the failure sets. -/
structure Control (F : Formula n) : Prop where
  obstruct : Obstructs F
  clean : F.Nodup
  size : 1<F.length
  wide : Wide F
  used : Full F
  no : ∀x,F.eval x=false

theorem control (n : ℕ) : Control (formula n) :=
  ⟨obstruction n,nodup n,by rw [rows]; omega,all_wide n,full n,unsat n⟩

theorem Control.perm {F G : Formula n} (c : Control F) (order : G.Perm F) : Control G where
  obstruct _ ha _ hp ne := by
    obtain ⟨x,d,hd,rest⟩:=c.obstruct _ (order.mem_iff.mp ha) _ (order.mem_iff.mp hp) ne
    exact ⟨x,d,order.mem_iff.mpr hd,rest⟩
  clean := order.nodup_iff.mpr c.clean
  size := order.length_eq ▸ c.size
  wide r hr := c.wide r (order.mem_iff.mp hr)
  used i := by obtain ⟨r,hr,h⟩:=c.used i; exact ⟨r,order.mem_iff.mpr hr,h⟩
  no x := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have yesF : F.eval x=true := List.all_eq_true.mpr
      (fun r hr=>List.all_eq_true.mp yes r (order.mem_iff.mpr hr))
    rw [c.no x] at yesF; contradiction

theorem Control.rename {F : Formula n} (c : Control F) (e : Fin n ≃ Fin k) : Control (F.relabel e) := by
  let rename := CNF.Clause.relabel (α:=Fin n) (β:=Fin k) e
  have inj : Function.Injective rename := by
    intro r s eq
    have undo (c : CNF.Clause (Fin n)) : (rename c).relabel e.symm=c := by
      simp [rename,CNF.Clause.relabel,List.map_map,Function.comp_def]
    exact (undo r).symm.trans ((congrArg (CNF.Clause.relabel e.symm) eq).trans (undo s))
  have transported (v : Bits n) (r : CNF.Clause (Fin n)) : (rename r).eval (v∘e.symm)=r.eval v := by
    rw [CNF.Clause.eval_relabel]; simp [Function.comp_assoc]
  refine ⟨?_,c.clean.map inj,by simpa [CNF.relabel] using c.size,?_,?_,fun x=>by
    rw [CNF.eval_relabel]; apply c.no⟩
  · intro r hr p hp ne
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hr
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hp
    obtain ⟨x,d,hd,diff,one,two,three⟩:=c.obstruct a ha b hb (fun eq=>ne (congrArg rename eq))
    exact ⟨x∘e.symm,rename d,List.mem_map.mpr ⟨d,hd,rfl⟩,fun h=>diff (inj h),
      (transported x a).trans one,(transported x d).trans two,(transported x b).trans three⟩
  · intro r hr; obtain ⟨a,mem,rfl⟩:=List.mem_map.mp hr
    change 3 < (scope (a.relabel e.toEmbedding)).card
    rw [ClauseLocalBlocks.scope_relabel,Finset.card_map]
    exact c.wide a mem
  · intro j; obtain ⟨i,rfl⟩:=e.surjective j
    obtain ⟨a,ha,hi⟩:=c.used i
    refine ⟨rename a,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
    obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hi
    exact List.mem_map.mpr ⟨(e l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,rfl⟩

open ClauseFrontierForest

/-- The guarded branch conditions of the actual solver force its exhaustive
fallback. The count charges whole original assignment checks. -/
theorem Control.executed {F : Formula n} (c : Control F) :
    minimum F=0 ∧ (plan F).certified=false ∧
    solve F=(projected F).result ∧ (projected F).result=none ∧ (projected F).tested=2^n := by
  have empty : (models F)=∅ := by ext x; simp [models,c.no]
  have lo : minimum F=0 := Nat.eq_zero_of_le_zero (by simpa only [empty,Finset.card_empty] using (minimum_spec F).1)
  obtain ⟨es,res⟩:=wide_parts c.wide
  have noPlan : (plan F).certified=false := by
    rw [plan,es,res]
    exact Bool.eq_false_iff.mpr (fun h=>no_order c.obstruct c.clean c.size (.refl _)
      ((prepare_certified ..).mp h))
  refine ⟨lo,noPlan,?_,exhaustive c.wide c.used c.no⟩
  change (if 0<minimum F then _ else if (plan F).certified then _ else _) = _
  simp [lo,noPlan]

end PhysicalPnp.ClauseFrontierForestCycle
