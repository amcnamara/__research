import SafeFindChain

namespace SafeFind.Padding
variable {p : Source} {v : Word} {l : Clause} {i : ℕ}

theorem chain_hit (g : Good (pack p) v) (hi : i < p.2.length)
    (mem : l ∈ chain p i) : Hit v l :=
  g.2.2 _ (in_pack.mpr ⟨_,hi,mem⟩)

theorem row_success (g : Good (pack p) v) (hi : i < p.2.length) : Hit v (row p i) := by
  have gate : ∀ j, j ≤ (row p i).length → bit v (loc p i j) = true →
      seen v (row p i) j = true := by
    intro j hj
    induction j with
    | zero =>
      have first := chain_hit g hi (chain_mem.mpr (.inl rfl))
      obtain ⟨_,h1,h2⟩ := first
      rw [List.mem_singleton.mp h1] at h2
      exact fun e => (Bool.false_ne_true (h2.symm.trans e)).elim
    | succ j ih =>
      intro h
      have c := chain_hit g hi (chain_mem.mpr (.inr (.inr ⟨j,hj,rfl⟩)))
      have pass := (rise_iff ..).mp c h
      rw [seen_next,Bool.or_eq_true]
      exact pass.imp_left (ih (by omega))
  obtain ⟨x,hx,hit⟩ := chain_hit g hi (chain_mem.mpr (.inr (.inl rfl)))
  rw [List.mem_singleton.mp hx] at hit
  exact (seen_last ..).mp (gate _ le_rfl hit)

theorem pull_good (well : Well p) (g : Good (pack p) v) : Good p (v.take p.1) := by
  refine ⟨?_,well,?_⟩
  · have len : v.length = total (base p) := g.1
    rw [List.length_take,len,Nat.min_eq_left (wide p)]
  intro l hl
  obtain ⟨j,hj,e⟩ := at_mem [] hl
  change row p j = l at e
  subst l
  obtain ⟨x,hx,hb⟩ := row_success g hj
  have small := well _ hl _ hx
  refine ⟨x,hx,?_⟩
  simpa only [bit,List.getD_eq_getElem?_getD,List.getElem?_take,if_pos small] using hb

def recover (f : Source → Answer) (p : Source) : Answer :=
  verify p ((f (pack p)).map fun v => v.take p.1)

theorem recover_code {f : Source → Answer} (cfg : Prog f) : Prog (recover f) := by
  have prep : Prog (fun p => f (pack p)) := cfg.seq (pack.program Prog.same)
  exact verify.program Prog.same (Prog.map (f:=fun p v => v.take p.1)
    prep (by find_prog))

theorem recovered {f : Source → Answer} (yes : ∃ w, Good p w)
    (hit : ∃ v ∈ f (pack p), Good (pack p) v) :
    ∃ w ∈ recover f p, Good p w := by
  obtain ⟨_,g⟩ := yes
  obtain ⟨v,hv,good⟩ := hit
  have mem : v.take p.1 ∈ (f (pack p)).map (fun v => v.take p.1) :=
    List.mem_map.mpr ⟨v,hv,rfl⟩
  have nonempty := verify_hit mem (pull_good g.2.1 good)
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact ⟨w,hw,(verify_checked p _).2 _ hw⟩

#print axioms pad_good
#print axioms pull_good

end SafeFind.Padding
