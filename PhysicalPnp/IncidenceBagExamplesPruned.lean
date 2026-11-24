import PhysicalPnp.IncidenceBagExamples
import PhysicalPnp.IncidenceBagDominance

/-! Actual stored rows of the reader after pruning at every node. Completed
permissive blocks retain one row, and the entire chart uses at most two rows
per table while a fresh variable is live. Opposed blocks retain all 2^k
rows, since their hit vectors form an antichain. -/

namespace PhysicalPnp.IncidenceBag.Examples

theorem permissive_pruned (k : ℕ) : (permissive k).pruned={(nilBits,allHit k)} := by
  let top : Row 0 k:=(nilBits,allHit k)
  have reachable : top∈(permissive k).table := by rw [permissive_table]; exact Finset.mem_univ _
  obtain ⟨s,keep,more⟩:=(pruned_cover _).enough top reachable
  have eq : s=top := Prod.ext (Subsingleton.elim ..) (funext (fun i=>more.2 i rfl))
  rw [eq] at keep
  ext r
  simp only [Finset.mem_singleton]
  exact ⟨fun hr=>pruned_rigid _ hr keep ⟨Subsingleton.elim ..,fun _ _=>rfl⟩,
    fun h=>h ▸ keep⟩

theorem opposed_incomparable (k : ℕ) (r s : Row 0 (slots k))
    (hr : r∈(opposed k).table) (hs : s∈(opposed k).table) (rel : Below r s) : r=s := by
  obtain ⟨x,hx⟩:=(pattern_iff k r.1 r.2).mp hr
  obtain ⟨y,hy⟩:=(pattern_iff k s.1 s.2).mp hs
  have eq:=pattern_rigid k x y (fun i=>by simpa only [←hx,←hy] using rel.2 i)
  exact Prod.ext rel.1 (hx.trans ((congrArg (pattern k) eq).trans hy.symm))

theorem opposed_pruned (k : ℕ) : (opposed k).pruned=(opposed k).table := by
  apply Finset.Subset.antisymm (pruned_cover _).actual
  intro r hr
  obtain ⟨s,keep,larger⟩:=(pruned_cover _).enough r hr
  exact (opposed_incomparable k r s hr ((pruned_cover _).actual keep) larger).symm ▸ keep

theorem opposed_pruned_count (k : ℕ) : (opposed k).pruned.card=2^k := by rw [opposed_pruned,opposed_count]

def peak (t : Tree v c) : ℕ :=
  match t with
  | .leaf=>t.pruned.card
  | .newVar u | .newClause u | .literal _ _ _ u | .forgetVar u | .forgetClause u | .permute _ _ u=>
    max t.pruned.card (peak u)
  | .join u w=>max t.pruned.card (max (peak u) (peak w))

private theorem capacity (rs : Finset (Row v c)) : (maxima rs).card≤rs.card :=
  Finset.card_le_card (Finset.filter_subset ..)

private theorem clause_cap (t : Tree v c) : t.newClause.pruned.card≤t.pruned.card :=
  (capacity _).trans Finset.card_image_le

private theorem var_cap (t : Tree v c) : t.newVar.pruned.card≤2*t.pruned.card := by
  calc
    _ ≤ (addValues t.pruned).card := capacity _
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ t.pruned).card := Finset.card_image_le
    _ = _ := by simp

private theorem literal_cap (t : Tree v c) i j b : (Tree.literal i j b t).pruned.card≤t.pruned.card :=
  (capacity _).trans Finset.card_image_le

theorem permissive_peak (k : ℕ) : peak (permissive k)≤2 := by
  induction k with
  | zero=>decide
  | succ k ih=>
    have one : (permissive k).pruned.card=1 := by rw [permissive_pruned]; simp
    have done_ : (permissive (k+1)).pruned.card=1 := by
      rw [permissive_pruned]; simp
    have c:=clause_cap (permissive k)
    have v:=var_cap (permissive k).newClause
    have lit:=literal_cap (permissive k).newClause.newVar 0 0 true
    change max _ (max _ (max _ (max _ (peak (permissive k)))))≤2
    omega

end PhysicalPnp.IncidenceBag.Examples
