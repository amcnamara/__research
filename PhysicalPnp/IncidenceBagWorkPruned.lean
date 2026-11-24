import PhysicalPnp.IncidenceBagWorkPrunedTable
import PhysicalPnp.IncidenceBagExamplesPruned

/-! Resource bounds for the materialized dominance reader. K is the greatest
number of retained rows at any node. A join generates at most K² candidates.
Both duplicate elimination and dominance comparisons are paid on that list. -/
namespace PhysicalPnp.IncidenceBag.Work.Pruned

def capacity (k : ℕ) := (k+1)^2+1

def layer (w k : ℕ) :=
  (rowCost w+1)*capacity k + (rowCost w+3)*(capacity k)^2 +
    (comparison w+1)*(capacity k)^2+1

private theorem root_peak (q : Tree v c) : q.pruned.card ≤ Examples.peak q := by
  cases q <;> simp [Examples.peak]

private theorem cost_mono {s w : ℕ} (h : s ≤ w) : rowCost s ≤ rowCost w := by unfold rowCost; gcongr

private theorem charge (xs : List (Packed v c)) (old visits s w k : ℕ) (priceFits : s ≤ w)
    (shapeFits : v+c ≤ w) (visit : visits ≤ capacity k) (raw : xs.length+1 ≤ capacity k) :
    old+(rowCost s+1)*visits+(compact (rowCost s) xs).work+
      (comparison (v+c)+1)*((compact (rowCost s) xs).value.length+1)^2 ≤ old+layer w k := by
  have cost:=cost_mono priceFits
  have fit : comparison (v+c) ≤ comparison w := by unfold comparison; gcongr; exact cost_mono shapeFits
  have kept:= (Nat.succ_le_succ (compact_length (rowCost s) xs)).trans raw
  have construct:=Nat.mul_le_mul (Nat.add_le_add_right cost 1) visit
  have duplicates:=(compact_work (rowCost s) xs).trans
    (Nat.mul_le_mul (Nat.add_le_add_right cost 3) (Nat.pow_le_pow_left raw 2))
  have checks:=Nat.mul_le_mul (Nat.add_le_add_right fit 1) (Nat.pow_le_pow_left kept 2)
  change (comparison (v+c)+1)*((compact (rowCost s) xs).value.length+1)^2 ≤ _ at checks
  unfold layer; omega

private theorem unary_bound (old : Job (List (Packed u g))) (f : Row u g→List (Row v c))
    {w k : ℕ} (oldWidth : u+g ≤ w) (newWidth : v+c ≤ w) (size : old.value.length ≤ k)
    (short : ∀a,(f a).length ≤ 2) : (keep (unary old f)).work ≤ old.work+layer w k := by
  have double : 2*k+1 ≤ capacity k := by unfold capacity; nlinarith [Nat.zero_le (k^2)]
  have steps := (Nat.succ_le_succ (Nat.mul_le_mul_left 2 size)).trans double
  have lits:=one_length old.value f 2 short
  exact charge (one old.value f) old.work (2*old.value.length+1) _ w k (max_le oldWidth newWidth)
    newWidth steps (by omega)

private theorem binary_bound (l r : Job (List (Packed v c))) {w k : ℕ} (small : v+c ≤ w)
    (left : l.value.length ≤ k) (right : r.value.length ≤ k) :
    (keep (binary l r)).work ≤ l.work+r.work+layer w k := by
  have visits : (l.value.length+1)*(r.value.length+1) ≤ (k+1)^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (Nat.succ_le_succ left) (Nat.succ_le_succ right)
  have size : (two l.value r.value joined).length ≤ l.value.length*r.value.length := by
    simpa using two_length l.value r.value joined 1 (fun a b=>by unfold joined; split <;> simp)
  have all:=size.trans ((Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)).trans visits)
  exact charge (two l.value r.value joined) (l.work+r.work) _ _ w k small small
    (visits.trans (Nat.le_succ _)) (Nat.succ_le_succ all)

private theorem rows_at (t : Term v c) {k : ℕ} (retained : Examples.peak (tree t) ≤ k) :
    (report t).value.length ≤ k := (row_count t).le.trans ((root_peak _).trans retained)

private theorem unary_node (t : Term u g) (f : Row u g→List (Row v c)) (short : ∀a,(f a).length ≤ 2)
    {w k : ℕ} (fits : max (v+c) (width t) ≤ w) (retained : Examples.peak (tree t) ≤ k)
    (ih : width t ≤ w → Examples.peak (tree t) ≤ k → (report t).work ≤ nodes t*layer w k) :
    (keep (unary (report t) f)).work ≤ (nodes t+1)*layer w k := by
  obtain ⟨root,child⟩:=max_le_iff.mp fits
  rw [Nat.succ_mul]
  exact (unary_bound (report t) f ((root_width t).trans child) root (rows_at t retained) short).trans
    (Nat.add_le_add_right (ih child retained) _)

theorem report_work (t : Term v c) (w k : ℕ) (widthCap : width t ≤ w) (kept : Examples.peak (tree t) ≤ k) :
    (report t).work ≤ nodes t*layer w k := by
  induction t with
  | leaf=>simp [report,nodes,layer]
  | newVar t ih=>exact unary_node t _ (by simp [varOut]) widthCap (max_le_iff.mp kept).2 ih
  | newClause t ih=>exact unary_node t _ (by simp [clauseOut]) widthCap (max_le_iff.mp kept).2 ih
  | forgetVar t ih=>exact unary_node t _ (by simp [forgetV]) widthCap (max_le_iff.mp kept).2 ih
  | forgetClause t ih=>exact unary_node t _ (by intro a; unfold forgetC; split <;> simp) widthCap (max_le_iff.mp kept).2 ih
  | literal i j s t ih=>exact unary_node t _ (by simp [literalOut]) widthCap (max_le_iff.mp kept).2 ih
  | permute σ τ t ih=>exact unary_node t _ (by simp [permOut]) widthCap (max_le_iff.mp kept).2 ih
  | join l r il ir=>
    obtain ⟨root,children⟩:=max_le_iff.mp widthCap
    obtain ⟨hl,hr⟩:=max_le_iff.mp children
    obtain ⟨left,right⟩:=max_le_iff.mp (max_le_iff.mp kept).2
    have h:=binary_bound (report l) (report r) root (rows_at l left) (rows_at r right)
    change (keep (binary (report l) (report r))).work ≤ (nodes l+nodes r+1)*layer w k
    rw [Nat.succ_mul,Nat.add_mul]
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add (il hl left) (ir hr right)) _)

theorem read_work (t : Term 0 0) (w k : ℕ) (widthCap : width t ≤ w) (kept : Examples.peak (tree t) ≤ k) :
    (read t).work ≤ nodes t*layer w k+18 := by
  have full:=report_work t w k widthCap kept
  have rows : (report t).value.length ≤ 1 := by rw [row_count,root_exact]; exact row_bound _
  have flag:=member_work (rowCost 0) (pack (nilBits,nilBits)) (report t).value
  change (report t).work+(member (rowCost 0) (pack (nilBits,nilBits)) (report t).value).work ≤ _
  norm_num [rowCost] at flag ⊢; omega

theorem permissive_shape (k : ℕ) :
    nodes (store (Examples.permissive k))=4*k+1 ∧ width (store (Examples.permissive k)) ≤ k+1 := by
  induction k with
  | zero=>simp [Examples.permissive,store,nodes,width]
  | succ k ih=>
    simp [Examples.permissive,Examples.single,store,nodes,width,bagSize,ih.1]
    omega

/-- The same growing term has 2^k exact terminal rows. Dominance needs
polynomial work throughout its construction, including all intermediate rows. -/
theorem permissive_work (k : ℕ) :
    (report (store (Examples.permissive k))).work ≤ (4*k+1)*layer (k+1) 2 := by
  obtain ⟨count,shape⟩:=permissive_shape k
  rw [← count]
  exact report_work _ _ _ shape (by simpa using Examples.permissive_peak k)

theorem opposed_rows (k : ℕ) : (report (store (Examples.opposed k))).value.length=2^k := by
  rw [row_count,tree_store,Examples.opposed_pruned_count]

end PhysicalPnp.IncidenceBag.Work.Pruned
