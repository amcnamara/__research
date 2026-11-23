import PhysicalPnp.ClauseLocalBlocksNumeric

/-! Place an input diagram and a six-site pin in disjoint portions of the
same numbered site set, padding precisely the binary input clauses. -/
namespace PhysicalPnp.ClausePairBlindCover

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (scope)

def data {n : ℕ} : Fin n ↪ Fin (n+6) :=
  ⟨fun i=>finSumFinEquiv (.inl i),fun _ _ h=>Sum.inl.inj (finSumFinEquiv.injective h)⟩

def gadget (n : ℕ) : Fin 6 ↪ Fin (n+6) :=
  ⟨fun j=>finSumFinEquiv (.inr j),fun _ _ h=>Sum.inr.inj (finSumFinEquiv.injective h)⟩

def flag (n : ℕ) := gadget n 0

theorem separated (i : Fin n) (j : Fin 6) : data i≠gadget n j := by
  intro h
  have bad : (Sum.inl i : Fin n ⊕ Fin 6)=.inr j := finSumFinEquiv.injective h
  cases bad

def combine (a : Fin n→Bool) (g : Fin 6→Bool) : Fin (n+6)→Bool :=
  Sum.elim a g ∘ finSumFinEquiv.symm

@[simp] theorem combine_data (a : Fin n→Bool) (g : Fin 6→Bool) : combine a g∘data=a := by
  funext i; change Sum.elim a g (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))=_; simp

@[simp] theorem combine_gadget (a : Fin n→Bool) (g : Fin 6→Bool) :
    combine a g∘gadget n=g := by
  funext i; change Sum.elim a g (finSumFinEquiv.symm (finSumFinEquiv (.inr i)))=_; simp

theorem combine_restrict (x : Fin (n+6)→Bool) : combine (x∘data) (x∘gadget n)=x := by
  funext i
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
  rcases z with d|g
  · exact congrFun (combine_data (x∘data) (x∘gadget n)) d
  · exact congrFun (combine_gadget (x∘data) (x∘gadget n)) g

def grow (c : CNF.Clause (Fin n)) : CNF.Clause (Fin (n+6)) :=
  if c.length=2 then c.relabel data ++ [(flag n,true)] else c.relabel data

private theorem row_at_false (c : CNF.Clause (Fin n)) (x : Fin (n+6)→Bool)
    (off : x (flag n)=false) : (grow c).eval x=c.eval (x∘data) := by
  by_cases h : c.length=2
  · simp [grow,h,CNF.Clause.eval,off,CNF.Clause.relabel,Function.comp_def]
  · simp [grow,h,CNF.Clause.eval_relabel]

theorem body_at_false (F : Formula n) (x : Fin (n+6)→Bool) (off : x (flag n)=false) :
    CNF.eval x (F.map grow)=F.eval (x∘data) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change ((grow c).eval x && CNF.eval x (cs.map grow))=(c.eval (x∘data) && CNF.eval (x∘data) cs)
    rw [row_at_false c x off,ih]

private def oldScope (s : Finset (Fin (n+6))) := Finset.univ.filter fun i : Fin n=>data i∈s

private theorem scope_grow (c : CNF.Clause (Fin n)) :
    oldScope (scope (grow c))=scope c := by
  ext i
  have old : data i∈scope (c.relabel data) ↔ i∈scope c := by
    rw [ClauseLocalBlocks.scope_relabel]; simp
  have flag_mem : data i≠flag n := separated i 0
  have app : scope (c.relabel data ++ [(flag n,true)])=scope (c.relabel data)∪{flag n} := by
    simp [scope]
  by_cases h : c.length=2 <;> simp [oldScope,grow,h,app,old,flag_mem]

private theorem scope_gadget (n : ℕ) (c : CNF.Clause (Fin 6)) :
    oldScope (scope (c.relabel (gadget n)))=∅ := by
  rw [ClauseLocalBlocks.scope_relabel]
  ext i
  simp [oldScope,Ne.symm (separated i _)]

private theorem row_names (c : CNF.Clause (Fin n)) :
    (c.relabel data).map Prod.fst=(c.map Prod.fst).map data := by
  simp [CNF.Clause.relabel,List.map_map,Function.comp_def]

theorem grow_proper (c : CNF.Clause (Fin n)) (names : (c.map Prod.fst).Nodup)
    (width : c.length=2 ∨ c.length=3) :
    ((grow c).map Prod.fst).Nodup ∧ (grow c).length=3 := by
  have distinct := names.map data.injective
  have fresh : flag n∉(c.map Prod.fst).map data := by
    rintro mem; obtain ⟨i,_,bad⟩ := List.mem_map.mp mem
    exact separated i 0 bad
  rcases width with h|h
  · rw [grow,if_pos h,List.map_append,row_names]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨distinct,by simp,?_⟩
      intro j member last
      have eq : j=flag n := List.mem_singleton.mp last
      exact fresh (eq ▸ member)
    · simp [CNF.Clause.relabel,h]
  · have no : c.length≠2 := by omega
    rw [grow,if_neg no,row_names]
    exact ⟨distinct,(List.length_map ..).trans h⟩

theorem mounted_proper (F : Formula n) (G : Formula 6) (nodup : (F.map scope).Nodup)
    (shape : ∀c∈F,(c.map Prod.fst).Nodup ∧ (c.length=2 ∨ c.length=3))
    (gad : (G.map scope).Nodup ∧ ∀ c∈G,(c.map Prod.fst).Nodup ∧ c.length=3) :
    (((F.map grow) ++ G.relabel (gadget n)).map scope).Nodup ∧
    ∀c∈((F.map grow) ++ G.relabel (gadget n)),(c.map Prod.fst).Nodup ∧ c.length=3 := by
  have original : (((F.map grow).map scope).map oldScope).Nodup := by
    simpa only [List.map_map,Function.comp_def,scope_grow] using nodup
  have small : ((F.map grow).map scope).Nodup := List.Nodup.of_map _ original
  have big : ((G.relabel (gadget n)).map scope).Nodup := by
    have ok := gad.1.map (Finset.map_injective (gadget n))
    simpa only [CNF.relabel,List.map_map,Function.comp_def,ClauseLocalBlocks.scope_relabel] using ok
  constructor
  · rw [List.map_append,List.nodup_append]
    refine ⟨small,big,?_⟩
    intro s left right
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp left
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mc
    obtain ⟨d,md,equal⟩ := List.mem_map.mp right
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp md
    have missing := congrArg oldScope equal
    rw [scope_grow,scope_gadget] at missing
    have empty : r=[] := by simpa [scope] using missing.symm
    have size := (shape r hr).2
    simp [empty] at size
  · intro c hc
    rcases List.mem_append.mp hc with h|h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact grow_proper r (shape r hr).1 (shape r hr).2
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      have args : (r.relabel (gadget n)).map Prod.fst=(r.map Prod.fst).map (gadget n) := by
        simp [CNF.Clause.relabel,List.map_map,Function.comp_def]
      rw [args]
      exact ⟨(gad.2 r hr).1.map (gadget n).injective,(List.length_map ..).trans (gad.2 r hr).2⟩

end PhysicalPnp.ClausePairBlindCover
