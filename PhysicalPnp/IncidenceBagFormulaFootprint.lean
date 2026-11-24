import PhysicalPnp.IncidenceBagFormulaWide

namespace PhysicalPnp.IncidenceBag.Formula

open Std.Sat

def nodes : Tree v c → ℕ
  | .leaf=>1
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetVar t | .forgetClause t | .permute _ _ t=>nodes t+1
  | .join l r=>nodes l+nodes r+1

def literalNodes : Tree v c → ℕ
  | .leaf=>0
  | .newVar t | .newClause t | .forgetVar t | .forgetClause t | .permute _ _ t=>literalNodes t
  | .literal _ _ _ t=>literalNodes t+1
  | .join l r=>literalNodes l+literalNodes r

def closedNodes : Tree v c → ℕ
  | .leaf=>0
  | .newVar t | .newClause t | .literal _ _ _ t | .forgetVar t | .permute _ _ t=>closedNodes t
  | .forgetClause t=>closedNodes t+1
  | .join l r=>closedNodes l+closedNodes r

def occurrences (f : CNF α) := (f.map List.length).sum

def payload (f : Fragment α c) := occurrences f.closed+∑j,(f.active j).length

private theorem updated_size (s : Fin c → CNF.Clause α) (j : Fin c) (l : α×Bool) :
    (∑i,(Function.update s j (l::s j) i).length)=(∑i,(s i).length)+1 := by
  have e (i : Fin c) : (Function.update s j (l::s j) i).length=
      (s i).length+(if i=j then 1 else 0) := by
    by_cases eq:i=j
    · subst i; simp
    · simp [eq,Function.update_of_ne eq]
  simp [e,Finset.sum_add_distrib]

theorem fragment_size (t : Tree v c) (names : Fin v→α) (fresh : Hidden t→α) :
    (fragment t names fresh).closed.length=closedNodes t ∧ payload (fragment t names fresh)=literalNodes t := by
  induction t with
  | leaf=>simp [fragment,payload,literalNodes,closedNodes,occurrences]
  | newVar t ih | forgetVar t ih=>exact ih _ _
  | newClause t ih=>
    obtain ⟨h,p⟩:=ih names fresh
    exact ⟨h,by simpa [fragment,payload,literalNodes,Fin.sum_univ_succ] using p⟩
  | literal i j b t ih=>
    obtain ⟨h,p⟩:=ih names fresh
    exact ⟨h,by simp only [fragment,payload,updated_size,literalNodes,←Nat.add_assoc]; rw [←p]; rfl⟩
  | forgetClause t ih=>
    obtain ⟨h,p⟩:=ih names fresh
    change _+1=_+1 ∧ _=literalNodes t
    refine ⟨congrArg (·+1) h,?_⟩
    rw [←p]; simp [payload,fragment,occurrences,Fin.sum_univ_succ,Fin.tail,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | join l r il ir=>
    obtain ⟨hl,pl⟩:=il names (fresh∘Sum.inl)
    obtain ⟨hr,pr⟩:=ir names (fresh∘Sum.inr)
    simp only [fragment,closedNodes,literalNodes,List.length_append,hl,hr,true_and,←pl,←pr,payload,
      occurrences,List.map_append,List.sum_append,Finset.sum_add_distrib]
    omega
  | permute σ τ t ih=>
    obtain ⟨h,p⟩:=ih (names∘σ.symm) fresh
    exact ⟨h,by simpa only [fragment,payload,literalNodes,Function.comp_apply,
      Equiv.sum_comp τ (fun i=>((fragment t (names∘σ.symm) fresh).active i).length)] using p⟩

theorem emitted_size (t : Tree 0 0) :
    (compile t).length=closedNodes t ∧ occurrences (compile t)=literalNodes t := by
  simpa [compile,payload] using fragment_size t Fin.elim0 (index t)

theorem counts_le_nodes (t : Tree v c) : count t+literalNodes t+closedNodes t ≤ nodes t := by
  induction t <;> simp_all only [count,literalNodes,closedNodes,nodes] <;> omega

private theorem open_nodes (n : ℕ) : nodes (allVars n)=n+1 := by induction n <;> simp_all [allVars,nodes]
private theorem lits_nodes (c : CNF.Clause (Fin n)) (t : Tree n 1) :
    nodes (insertLits c t)=c.length+nodes t := by
  induction c with
  | nil=>simp [insertLits]
  | cons l c ih=>change nodes (insertLits c t)+1=_; rw [ih,List.length_cons]; omega

private theorem rows_nodes (f : CNF (Fin n)) : nodes (rows n f)=n+1+2*f.length+occurrences f := by
  induction f with
  | nil=>simp [rows,open_nodes,occurrences]
  | cons c f ih=>
    change nodes (insertLits c (.newClause (rows n f)))+1=_
    rw [lits_nodes]
    change c.length+(nodes (rows n f)+1)+1=_
    simp [ih,occurrences]; omega

private theorem close_nodes (n : ℕ) (t : Tree n c) : nodes (closeVars n t)=nodes t+n := by
  induction n with
  | zero=>simp [closeVars]
  | succ n ih=>simp [closeVars,ih,nodes,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem wide_nodes (f : CNF (Fin n)) : nodes (wideTree f)=2*n+1+2*f.length+occurrences f := by
  rw [wideTree,close_nodes,rows_nodes]; omega

theorem raw_nodes (x : Word) (p : SpectralRawFormula.Packed) (read : SpectralRawFormula.parse x=some p) :
    nodes (fromPacked p).tree ≤ 3*x.length+1 := by
  obtain ⟨names,counts⟩:=SpectralRawFormula.parse_budget x p read
  change nodes (wideTree p.formula) ≤ _
  rw [wide_nodes]
  unfold occurrences; omega

end PhysicalPnp.IncidenceBag.Formula
