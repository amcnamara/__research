import PhysicalPnp.ClauseTwoTerminalCurrent

/-! Every clause with at least two occurrences accepts a half-integral unit
current in this local relaxation. Two explicit legal switch tapes realize its
per-cell marginals. Conservation is imposed on their signed mean. -/
namespace PhysicalPnp.ClauseTwoTerminal.Current

open Std.Sat
open ClauseSyndrome (Choice)
open LocalReferenceSpin (Formula Occ allOccurrences)
open scoped BigOperators

def keepFirstTwo (F : Formula n) (k : Fin (allOccurrences F).length) : Bool := (address F k).2.val<2

private theorem sum_two (n : ℕ) (h : 2≤n) (z : ℤ) :
    ((List.finRange n).map (fun i=>if i.val<2 then z else 0)).sum=2*z := by
  rw [←List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  obtain ⟨m,rfl⟩ : ∃m,n=m+2 := ⟨n-2,by omega⟩
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  have late (i : Fin m) : ¬i.val+1+1<2 := by omega
  simp [Function.comp_def,two_mul,late]

private theorem clause_current (F : Formula n) (wide : ∀c : Fin F.length,2≤F[c].length)
    (j : Fin (Size (n+1) F.length (allOccurrences F).length)) :
    ((order F).map (fun k=>if keepFirstTwo F k then
      through (stageArc _ (clauseStage (n+1) ((wiring F k).clauseId))) j else 0)).sum =
    2*(∑c : Fin F.length,through (stageArc _ (clauseStage (n+1) c)) j) := by
  let g (c : Fin F.length) := through (stageArc (allOccurrences F).length (clauseStage (n+1) c)) j
  let f (o : Occ F) := if o.2.val<2 then g o.1 else 0
  have each (c : Fin F.length) :
      (((List.finRange F[c].length).map (Sigma.mk c)).map f).sum=2*g c := by
    rw [List.map_map]
    simpa [f,Function.comp_def] using sum_two _ (wide c) (g c)
  have enumeration : (List.finRange (allOccurrences F).length).map (allOccurrences F).get=allOccurrences F := by
    rw [←List.ofFn_id,List.map_ofFn]; simp
  simp only [order,keepFirstTwo,decide_eq_true_eq,wiring,address]
  change ((List.finRange (allOccurrences F).length).map (f ∘ (allOccurrences F).get)).sum=2*∑c,g c
  rw [←List.map_map (g:=f) (f:=(allOccurrences F).get),enumeration]
  unfold allOccurrences

  have collect {A : Type} (xs : List A) (h : A→List ℤ) :
      (xs.flatMap h).sum=(xs.map (fun i=>(h i).sum)).sum := by
    induction xs <;> simp_all
  rw [List.map_flatMap,collect]
  simp only [Function.comp_apply,each]
  rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn,Finset.mul_sum]
  rfl

/-- A complete physical pair of legal frames with one unit of signed current
per frame on average, entering at the source and leaving at the sink. -/
theorem relaxed (F : Formula n) (wide : ∀c : Fin F.length,2≤F[c].length) :
    let P := publish F
    let a := first (n+1) (order F)
    let b := second (n+1) (order F) (keepFirstTwo F)
    a.length=P.switches.length ∧ b.length=P.switches.length ∧
    ∀j, reading P.switches a j+reading P.switches b j=2*through ⟨P.source,P.sink⟩ j := by
  obtain ⟨l,r⟩ := lengths (wiring F) (order F) (keepFirstTwo F)
  refine ⟨l,r,fun j=>?_⟩
  rw [show (publish F).switches=contacts (wiring F) (order F) from rfl,two_frames,balance,clause_current F wide]
  rw [←mul_add]
  apply congrArg (2*·)
  have telescope := chain (n+1+F.length) (allOccurrences F).length j
  rw [Fin.sum_univ_add] at telescope
  exact telescope

/-- All four sign combinations on two variables, each written as a disjunction.
Exactly one clause fails on each possible assignment. -/
def square : Formula 2 :=
  [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,true)],[(0,false),(1,false)]]

theorem square_unsat : ¬∃x,square.eval x=true := by decide +kernel

theorem square_mean_only :
    (publish square).target∉ClauseSyndrome.outputs (publish square).board ∧
    ∃a b : List Choice, a.length=(publish square).switches.length ∧ b.length=(publish square).switches.length ∧
      ∀j, reading (publish square).switches a j+reading (publish square).switches b j=
        2*through ⟨(publish square).source,(publish square).sink⟩ j :=
  ⟨fun h=>square_unsat ((published_iff square).mp h),_,_,relaxed square (by decide +kernel)⟩

end PhysicalPnp.ClauseTwoTerminal.Current
