import PhysicalPnp.ClauseOccurrenceCycleShape
import PhysicalPnp.ClauseLocalBlocksNumeric

/-! Exact list of ordinary clauses obtained when every occurrence and relay
is renamed to its source variable. The recovered source clauses appear in
their original order. Each remaining constraint is an explicit tautology. -/
namespace PhysicalPnp.ClauseOccurrenceQuotient

open Std.Sat (CNF)
open ClauseOccurrenceCycle
open ClauseLocalBlocks (fiber ByScopeAffine Narrow)

def owner (A : Source n m) : Fin (sites n m) → Fin n :=
  let atPort (p : Occ m) := (A p.1 p.2).1
  (Sum.elim id (Sum.elim atPort atPort)) ∘ (siteIndex n m).symm

@[simp] theorem owner_data (A : Source n m) (i : Fin n) : owner A (data m i)=i := by
  simp [owner,data]

@[simp] theorem owner_clone (A : Source n m) (p : Occ m) : owner A (clone n p)=(A p.1 p.2).1 := by
  simp [owner,clone]

@[simp] theorem owner_relay (A : Source n m) (p : Occ m) : owner A (relay n p)=(A p.1 p.2).1 := by
  simp [owner,relay]

theorem lift_owner (A : Source n m) (x : Bits n) : lift A x=x∘owner A := by
  funext j
  obtain ⟨s,rfl⟩ := (siteIndex n m).surjective j
  rcases s with i|p|p <;> simp [lift,owner]

/-- One copy of the ordered list of tautological implications, one per literal
occurrence. The construction emits this list three times. -/
def tautologies (A : Source n m) (f : Fin n → Fin k) : LocalReferenceSpin.Formula k :=
  List.ofFn fun t : Fin (m*3) =>
    let p := (finProdFinEquiv (m:=m) (n:=3)).symm t
    let i := f (A p.1 p.2).1
    implication i i

private theorem mixed (l : α ≃ Fin u) (r : β ≃ Fin v) (f : α ⊕ β → γ) :
    List.ofFn (f ∘ ((l.sumCongr r).trans finSumFinEquiv).symm) =
    List.ofFn (fun i=>f (.inl (l.symm i))) ++ List.ofFn (fun j=>f (.inr (r.symm j))) := by
  rw [List.ofFn_add (m:=u) (n:=v)]
  simp [Function.comp_def]

theorem full_list (A : Source n m) (f : Fin n → Fin k) :
    (formula A).relabel (f∘owner A)=(original A).relabel f ++
      (tautologies A f ++ (tautologies A f ++ tautologies A f)) := by
  have parts {γ : Type} (g : Tag m → γ) :
      List.ofFn (g∘(tagIndex m).symm)=
      List.ofFn (fun i=>g (.inl i)) ++
      (List.ofFn (fun i=>g (.inr (.inl (finProdFinEquiv.symm i)))) ++
      (List.ofFn (fun i=>g (.inr (.inr (.inl (finProdFinEquiv.symm i))))) ++
       List.ofFn (fun i=>g (.inr (.inr (.inr (finProdFinEquiv.symm i))))))) := by
    let p : Occ m ≃ Fin (m*3) := finProdFinEquiv
    let a := (p.sumCongr p).trans finSumFinEquiv
    let b := (p.sumCongr a).trans finSumFinEquiv
    have inner := mixed p p (fun t=>g (.inr (.inr t)))
    have middle := mixed p a (fun t=>g (.inr t))
    have outer := mixed (Equiv.refl (Fin m)) b g
    exact outer.trans (congrArg (List.append _) (middle.trans (congrArg (List.append _) inner)))
  change (List.ofFn (row A∘(tagIndex m).symm)).map (CNF.Clause.relabel (f∘owner A))=_
  rw [List.map_ofFn]
  change List.ofFn ((CNF.Clause.relabel (f∘owner A)∘row A)∘(tagIndex m).symm)=_
  rw [parts]
  simp [original,tautologies,CNF.relabel,row,implication,CNF.Clause.relabel,List.map_ofFn,
    Function.comp_def,origin]

private theorem tautological (A : Source n m) (f : Fin n→Fin k) (c : CNF.Clause (Fin k))
    (member : c ∈ tautologies A f) (x : Bits k) : c.eval x=true := by
  obtain ⟨u,rfl⟩ := List.mem_ofFn.mp member
  simp [implication,CNF.Clause.eval]

private theorem taut_value (A : Source n m) (f : Fin n→Fin k) (x : Bits k) :
    (tautologies A f).eval x=true := List.all_eq_true.mpr fun c mem=>tautological A f c mem x

private theorem taut_fiber (A : Source n m) (f : Fin n→Fin k) (s : Finset (Fin k)) (x : Bits k) :
    (fiber (tautologies A f) s).eval x=true :=
  List.all_eq_true.mpr fun c mem=>tautological A f c (List.mem_filter.mp mem).1 x

theorem fiber_value (A : Source n m) (f : Fin n→Fin k) (s : Finset (Fin k)) (x : Bits k) :
    (fiber ((formula A).relabel (f∘owner A)) s).eval x=(fiber ((original A).relabel f) s).eval x := by
  have distribute (F G : LocalReferenceSpin.Formula k) : fiber (F++G) s=fiber F s++fiber G s := List.filter_append ..
  simp only [full_list,distribute,CNF.eval_append,taut_fiber,Bool.and_true]

theorem whole_value (A : Source n m) (f : Fin n→Fin k) (x : Bits k) :
    ((formula A).relabel (f∘owner A)).eval x=(original A).eval (x∘f) := by
  simp only [full_list,CNF.eval_append,taut_value,Bool.and_true,CNF.eval_relabel]

theorem affine_relabel (A : Source n m) (f : Fin n ↪ Fin k) (aff : ByScopeAffine (original A)) :
    ByScopeAffine ((formula A).relabel (f∘owner A)) := by
  have originalAffine := (ClauseLocalBlocks.affine_rename f (original A)).mpr aff
  intro s x y z hx hy hz
  simp only [fiber_value] at hx hy hz ⊢
  exact originalAffine s x y z hx hy hz

/-- Renaming keeps every original clause record within the ternary input limit. -/
theorem narrow_relabel (A : Source n m) (q : Fin (sites n m)→Fin k) :
    Narrow ((formula A).relabel q) := by
  apply ClauseLocalBlocks.width_three
  intro c member
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp member
  have count := ((proper_scopes A).2 d hd).2
  simpa only [CNF.Clause.relabel,List.length_map] using (show d.length≤3 by omega)

end PhysicalPnp.ClauseOccurrenceQuotient
