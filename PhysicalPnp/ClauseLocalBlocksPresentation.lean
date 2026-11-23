import PhysicalPnp.ClauseLocalBlocks

/-! A public change of variable names, clause order and the order of
literals within each clause preserves the local affine promise. -/
namespace PhysicalPnp.ClauseLocalBlocks
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Bits xor3)

def Presentation (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) : Prop :=
  ∃ H : Formula m,(F.relabel e).Perm H ∧ List.Forall₂ List.Perm H G

theorem scope_relabel [DecidableEq α] [DecidableEq β] (e : α ↪ β) (c : CNF.Clause α) :
    scope (c.relabel e)=(scope c).map e := by
  ext v
  simp only [scope,CNF.Clause.relabel,List.mem_toFinset,List.mem_map,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,rfl⟩; exact ⟨l.1,⟨l,hl,rfl⟩,rfl⟩
  · rintro ⟨_,⟨l,hl,rfl⟩,rfl⟩; exact ⟨_,⟨l,hl,rfl⟩,rfl⟩

theorem fiber_relabel [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) (s : Finset α) :
    fiber (F.relabel e) (s.map e)=(fiber F s).relabel e := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    by_cases hit : scope c=s <;> simp [fiber,CNF.relabel,scope_relabel,hit] at ih ⊢ <;> exact ih

private theorem clause_perm (c d : CNF.Clause (Fin n)) (h : c.Perm d) :
    scope c=scope d ∧ ∀ x : Bits n,c.eval x=d.eval x := by
  refine ⟨?_,?_⟩
  · ext i
    exact List.mem_toFinset.trans ((h.map Prod.fst).mem_iff.trans List.mem_toFinset.symm)
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.Clause.eval,List.any_eq_true]
    exact ⟨fun ⟨l,hl,ok⟩=>⟨l,h.mem_iff.mp hl,ok⟩,fun ⟨l,hl,ok⟩=>⟨l,h.mem_iff.mpr hl,ok⟩⟩

private theorem outer_eval {F G : Formula n} (p : F.Perm G) (x : Bits n) : F.eval x=G.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval,List.all_eq_true]
  exact ⟨fun h c hc=>h c (p.mem_iff.mpr hc),fun h c hc=>h c (p.mem_iff.mp hc)⟩

private theorem inner {F G : Formula n} (pair : List.Forall₂ List.Perm F G) :
    (Narrow F↔Narrow G) ∧ (∀ x : Bits n,F.eval x=G.eval x) ∧
    ∀ s (x : Bits n),(fiber F s).eval x=(fiber G s).eval x := by
  induction pair with
  | nil => exact ⟨Iff.rfl,fun _=>rfl,fun _ _=>rfl⟩
  | @cons c d F G hd _ ih =>
    obtain ⟨names,same⟩ := clause_perm _ _ hd
    refine ⟨?_,?_,?_⟩
    · simpa only [Narrow,List.forall_mem_cons,names] using and_congr_right (fun _=>ih.1)
    · intro x
      change (c.eval x && CNF.eval x F)=(d.eval x && CNF.eval x G)
      rw [same,ih.2.1]
    · intro s x
      have tail := ih.2.2 s x
      by_cases hit : scope d=s <;> simp [fiber,names,hit,same,tail] at tail ⊢

theorem presented_fiber (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (p : Presentation e F G)
    (s : Finset (Fin n)) (x : Bits m) :
    (fiber G (s.map e.toEmbedding)).eval x=(fiber F s).eval (x∘e) := by
  obtain ⟨H,outer,ins⟩ := p
  have a := (inner ins).2.2 (s.map e.toEmbedding) x
  have b := outer_eval (outer.filter (fun c=>decide (scope c=s.map e.toEmbedding))) x
  rw [←CNF.eval_relabel]
  exact a.symm.trans (b.symm.trans (congrArg (CNF.eval x) (fiber_relabel e.toEmbedding F s)))

theorem presented (e : Fin n ≃ Fin m) (F : Formula n) (G : Formula m) (p : Presentation e F G)
    (small : Narrow F) (affine : ByScopeAffine F) :
    Narrow G ∧ ByScopeAffine G ∧ ∀ x : Bits m,G.eval x=F.eval (x∘e) := by
  obtain ⟨H,outer,ins⟩ := p
  have both := inner ins
  refine ⟨both.1.mp ?_,?_,?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (outer.mem_iff.mpr hc)
    change (scope (a.relabel e.toEmbedding)).card≤3
    rw [scope_relabel,Finset.card_map]
    exact small _ ha
  · intro t x y z hx hy hz
    let s := t.map e.symm.toEmbedding
    have id : s.map e.toEmbedding=t := by ext i; simp [s]
    have equal (w : Bits m) : (fiber G t).eval w=(fiber F s).eval (w∘e) :=
      id ▸ presented_fiber e F G ⟨H,outer,ins⟩ s w
    simp only [equal] at hx hy hz ⊢
    exact affine s _ _ _ hx hy hz
  · intro x
    exact (both.2.1 x).symm.trans ((outer_eval outer x).symm.trans (CNF.eval_relabel e x F))

end PhysicalPnp.ClauseLocalBlocks
