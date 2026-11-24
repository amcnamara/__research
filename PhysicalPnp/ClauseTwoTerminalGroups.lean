import PhysicalPnp.ClauseTwoTerminalContacts

/-! The switch-label graph of the compiler has a restricted form. Each variable
has its own pair of labels. Each clause has one central label and one private
subdivision-edge label for each occurrence. Different groups share no label. -/
namespace PhysicalPnp.ClauseTwoTerminal.Groups

open ClauseSyndrome (Signal Cell)
open scoped symmDiff

def anchor (W : Wiring v c q) : Fin (Size v c q)→Fin (v+c+1) :=
  Fin.addCases id (fun k=>(variableStage c (W k).variableId).succ)

@[simp] theorem anchor_port (W : Wiring v c q) (i : Fin (v+c+1)) : anchor W (port q i)=i := by
  simp [anchor,port]

@[simp] theorem anchor_joint (W : Wiring v c q) (k : Fin q) :
    anchor W (joint (v+c) k)=(variableStage c (W k).variableId).succ := by simp [anchor,joint]

theorem anchor_tip (W : Wiring v c q) (ids : List (Fin q)) (i : Fin v) (b : Bool) :
    anchor W (tip W ids i b)=(variableStage c i).succ := by
  induction ids with
  | nil=>simp [tip]
  | cons k ks ih=>
    rw [tip]; split
    · rename_i h; rw [h.1,anchor_joint]
    · exact ih

private theorem pair_of (a b : Fin r) (h : a≠b) : edge a b={a,b} := by
  ext j
  by_cases eq : j=a <;> simp_all [edge,Finset.mem_symmDiff]

private theorem carries (f : Fin r→Fin d) (a b c e : Fin r) (eq : edge a b=edge c e) :
    edge (f a) (f b)=edge (f c) (f e) := by
  by_cases ab : a=b
  · subst b
    have ce : c=e := symmDiff_eq_bot.mp (by simpa [edge] using eq.symm) |> Finset.singleton_injective
    simp [ce,edge]
  by_cases ce : c=e
  · subst e
    have zero : edge a b=∅ := eq.trans (by simp [edge])
    have impossible := congrArg Finset.card zero
    simp [edge_two _ _ ab] at impossible
  rw [pair_of _ _ ab,pair_of _ _ ce] at eq
  have ha : a=c ∨ a=e := by
    have m : a∈({a,b} : Finset (Fin r)) := by simp
    rw [eq] at m; simpa using m
  have hb : b=c ∨ b=e := by
    have m : b∈({a,b} : Finset (Fin r)) := by simp
    rw [eq] at m; simpa using m
  rcases ha with h|h <;> rcases hb with k|k <;> simp_all [edge,symmDiff_comm]

private theorem stage_unique (i j : Fin s) : edge i.castSucc i.succ=edge j.castSucc j.succ ↔ i=j := by
  rw [←boundary_one,←boundary_one,boundary_injective.eq_iff,Finset.singleton_inj]

private theorem stage_nonzero (i : Fin s) : edge i.castSucc i.succ≠∅ := by
  intro eq
  apply Finset.singleton_ne_empty i
  apply boundary_injective
  simpa only [boundary_one,boundary_zero] using eq

theorem separate_roots (W : Wiring v c q) (ids : List (Fin q)) (i j : Fin v) (b d : Bool)
    (eq : atRoot W ids i b=atRoot W ids j d) : i=j := by
  have mapped := carries (anchor W) _ _ _ _ eq
  simp only [anchor_port,anchor_tip,stage_unique,var_eq] at mapped
  exact mapped

theorem root_not_split (W : Wiring v c q) (ids ks : List (Fin q)) (i : Fin v) (b : Bool) (k : Fin q) :
    atRoot W ids i b≠splitEdge W k ks := by
  intro eq
  have mapped := carries (anchor W) _ _ _ _ eq
  simp only [anchor_port,anchor_tip,anchor_joint] at mapped
  exact stage_nonzero _ (by simpa only [edge,symmDiff_self] using mapped)

theorem root_not_clause (W : Wiring v c q) (ids : List (Fin q)) (i : Fin v) (b : Bool) (h : Fin c) :
    atRoot W ids i b≠stageEdge q (clauseStage v h) := by
  intro eq
  have mapped := carries (anchor W) _ _ _ _ eq
  exact var_ne_clause i h ((stage_unique ..).mp (by simpa only [anchor_port,anchor_tip] using mapped))

theorem split_not_clause (W : Wiring v c q) (k : Fin q) (ks : List (Fin q)) (h : Fin c) :
    splitEdge W k ks≠stageEdge q (clauseStage v h) := by
  intro eq
  have mapped := carries (anchor W) _ _ _ _ eq
  simp only [anchor_port,anchor_tip,anchor_joint] at mapped
  exact stage_nonzero _ (by simpa only [edge,symmDiff_self] using mapped.symm)

theorem same_clause (q : ℕ) (i j : Fin c) :
    stageEdge q (clauseStage v i)=stageEdge q (clauseStage v j) ↔ i=j := by
  rw [←code_one,←code_one,code_injective.eq_iff,Finset.singleton_inj,clause_eq]

def splits (W : Wiring v c q) : List (Fin q)→List (Signal (Size v c q))
  | []=>[]
  | k::ks=>splitEdge W k ks::splits W ks

private theorem older (W : Wiring v c q) (ids : List (Fin q)) (k : Fin q) (fresh : k∉ids) :
    ∀s∈splits W ids, joint (v+c) k∉s := by
  induction ids with
  | nil=>simp [splits]
  | cons h hs ih=>
    obtain ⟨ne,rest⟩ : k≠h ∧ k∉hs := by simpa using fresh
    intro s m
    rcases List.mem_cons.mp m with rfl|m
    · have other : joint (v+c) k≠joint (v+c) h := fun e=>ne (joint_injective e)
      simp [splitEdge,edge,Finset.mem_symmDiff,(fresh_tip W hs k rest _ _).symm,other]
    · exact ih rest s m

theorem private_splices (W : Wiring v c q) (ids : List (Fin q)) (nd : ids.Nodup) : (splits W ids).Nodup := by
  induction ids with
  | nil=>simp [splits]
  | cons k ks ih=>
    obtain ⟨fresh,old⟩:=List.nodup_cons.mp nd
    apply List.nodup_cons.mpr ⟨?_,ih old⟩
    intro seen
    exact older W ks k fresh _ seen (split_contains W k ks fresh)

end PhysicalPnp.ClauseTwoTerminal.Groups
