import PhysicalPnp.IncidenceBagColorTwins

/-! CNF over the demand bits alone has an exact exponential clause minimum
on the twin odd cycles. Each choice of one twin at every position is a
different minimal rejected demand. The direct reader scans only the pairs. -/
namespace PhysicalPnp.IncidenceBag.Color.Twins

open Std.Sat

def selected (s : Bits n) (u : Fin (n*2)) : Bool :=
  let p := (numbering n).symm u
  p.2 == s p.1

@[simp] theorem selected_site (s : Bits n) (i : Fin n) (b : Bool) :
    selected s (site i b)=(b==s i) := by simp [selected,site]

private theorem no_hole (s : Bits n) : ¬Hole (selected s) := by
  rintro ⟨i,left,right⟩
  cases e:s i <;> simp_all

private theorem removed (s : Bits n) (i : Fin n) :
    Hole (Function.update (selected s) (site i (s i)) false) := by
  refine ⟨i,?_⟩
  cases e:s i <;> simp [site,Function.update_apply,selected,e]

/-- If a rejected clause becomes true on clearing one bit, it contains
the negative literal for that bit. This permits clauses of arbitrary signs. -/
private theorem sensitive (c : CNF.Clause (Fin n)) (f : Bits n) (v : Fin n)
    (old : c.eval f≠true) (changed : c.eval (Function.update f v false)=true) : (v,false)∈c := by
  obtain ⟨⟨j,b⟩,mem,ok⟩:=List.any_eq_true.mp changed
  change (Function.update f v false j == b)=true at ok
  by_cases eq:j=v
  · subst j
    simp only [Function.update_self,beq_iff_eq] at ok
    exact ok.symm ▸ mem
  · rw [Function.update_of_ne eq] at ok
    exact (old (List.any_eq_true.mpr ⟨(j,b),mem,ok⟩)).elim

theorem clause_minimum (k : ℕ) (F : CNF (Fin (Cycle.size k*2)))
    (correct : ∀ f,F.eval f=true ↔ (nilBits,f)∈(chart k).table) : 2^(Cycle.size k) ≤ F.length := by
  classical
  let n:=Cycle.size k
  have bad (s : Bits n) : ∃ j : Fin F.length,(F.get j).eval (selected s)≠true := by
    by_contra! allGood
    have yes : F.eval (selected s)=true := List.all_eq_true.mpr (fun c mem => by
      obtain ⟨j,rfl⟩:=List.mem_iff_get.mp mem
      exact allGood j)
    exact no_hole s ((request k _).mp ((correct _).mp yes))
  let pos (s : Bits n) := Classical.choose (bad s)
  have fails (s : Bits n) : (F.get (pos s)).eval (selected s)≠true := Classical.choose_spec (bad s)
  have literal (s : Bits n) (i : Fin n) : (site i (s i),false)∈F.get (pos s) := by
    have accepted := (correct _).mpr ((request k _).mpr (removed s i))
    exact sensitive _ _ _ (fails s) (List.all_eq_true.mp accepted _ (List.get_mem ..))
  have inj : Function.Injective pos := by
    intro s t same
    funext i
    by_contra diff
    have mem:=literal s i
    rw [same] at mem
    exact fails t (List.any_eq_true.mpr ⟨(site i (s i),false),mem,by simpa using diff⟩)
  simpa [Bits,n] using Fintype.card_le_of_injective pos inj

def transversal (s : Bits n) : CNF.Clause (Fin (n*2)) :=
  (List.finRange n).map fun i => (site i (s i),false)

noncomputable def expansion (n : ℕ) : CNF (Fin (n*2)) :=
  (Finset.univ : Finset (Bits n)).toList.map transversal

theorem expanded_length (n : ℕ) : (expansion n).length=2^n := by simp [expansion,Bits]

theorem expanded_correct (k : ℕ) (f : Bits (Cycle.size k*2)) :
    (expansion (Cycle.size k)).eval f=true ↔ (nilBits,f)∈(chart k).table := by
  rw [request]
  have allRows : (expansion (Cycle.size k)).eval f=true ↔
      ∀ s : Bits (Cycle.size k), ∃ i, f (site i (s i))=false := by
    simp [expansion,CNF.eval,transversal,CNF.Clause.eval,List.all_eq_true,List.any_eq_true]
  rw [allRows]
  constructor
  · intro ok
    obtain ⟨i,off⟩:=ok (pick f)
    rw [picked f i] at off
    exact ⟨i,by simpa [active] using off⟩
  · rintro ⟨i,lo,hi⟩ s
    exact ⟨i,by cases s i <;> assumption⟩

end PhysicalPnp.IncidenceBag.Color.Twins
