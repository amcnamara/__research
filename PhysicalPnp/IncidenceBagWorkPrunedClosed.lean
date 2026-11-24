import PhysicalPnp.IncidenceBagWorkPrunedRate
import PhysicalPnp.IncidenceBagExamplesCompletion

/-! The polynomial dominance speedup extends to closed decisions on matched
positive and negative instances. The negative member appends an open empty
clause before requiring all open clauses to have been hit. -/
namespace PhysicalPnp.IncidenceBag.Work.Pruned

def closed (k : ℕ) : Bool → Tree 0 0
  | true=>Examples.close k (Examples.permissive k)
  | false=>Examples.close (k+1) (Examples.permissive k).newClause

private theorem root_le (t : Tree v c) : t.pruned.card ≤ Examples.peak t := by cases t <;> simp [Examples.peak]
private theorem small (s : Finset (Row v c)) : (maxima s).card ≤ s.card :=
  Finset.card_le_card (Finset.filter_subset ..)

private theorem forget_peak (t : Tree v (c+1)) : Examples.peak t.forgetClause ≤ Examples.peak t := by
  apply max_le _ le_rfl
  exact (small _).trans (Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset ..)).trans (root_le t)))

private theorem clause_peak (t : Tree v c) : Examples.peak t.newClause ≤ Examples.peak t := by
  apply max_le _ le_rfl
  exact (small _).trans (Finset.card_image_le.trans (root_le t))

private theorem close_resources (c : ℕ) (t : Tree 0 c) :
    nodes (store (Examples.close c t))=nodes (store t)+c ∧
    width (store (Examples.close c t)) ≤ width (store t) ∧
    Examples.peak (Examples.close c t) ≤ Examples.peak t ∧
    (Work.report (store t)).work ≤ (Work.report (store (Examples.close c t))).work := by
  induction c with
  | zero=>simp [Examples.close]
  | succ c ih=>
    obtain ⟨nn,ww,pp,cc⟩:=ih t.forgetClause
    have wide : width (store t.forgetClause) ≤ width (store t) := by
      change max (0+c) (width (store t)) ≤ width (store t)
      have w:=root_width (store t); omega
    have charge : (Work.report (store t)).work ≤ (Work.report (store t.forgetClause)).work := by
      change _ ≤ (Work.report (store t)).work+_+_
      omega
    change _ ∧ _ ∧ _ ∧ _
    refine ⟨?_,ww.trans wide,pp.trans (forget_peak t),charge.trans cc⟩
    rw [Examples.close,nn]; change nodes (store t)+1+c=nodes (store t)+(c+1); omega

theorem closed_value (k : ℕ) (b : Bool) : (read (store (closed k b))).value=b := by
  rw [read_value,tree_store]
  cases b with
  | true=>
    apply decide_eq_true
    apply (Examples.close_mem k _).mpr
    rw [Examples.permissive_table]; exact Finset.mem_univ _
  | false=>
    apply Bool.eq_false_iff.mpr
    intro accepted
    have mem:=(Examples.close_mem (k+1) (Examples.permissive k).newClause).mp (of_decide_eq_true accepted)
    obtain ⟨row,_,impossible⟩:=Finset.mem_image.mp mem
    exact Bool.noConfusion (congrArg (fun z : Row 0 (k+1)=>z.2 0) impossible)

theorem closed_bounds (k : ℕ) (b : Bool) :
    nodes (store (closed k b)) ≤ 5*k+3 ∧ width (store (closed k b)) ≤ k+1 ∧
    Examples.peak (closed k b) ≤ 2 := by
  obtain ⟨n,w⟩:=permissive_shape k
  cases b with
  | true=>
    obtain ⟨nn,ww,pp,_⟩:=close_resources k (Examples.permissive k)
    exact ⟨by change nodes (store (Examples.close k (Examples.permissive k))) ≤ _; omega,ww.trans w,pp.trans (Examples.permissive_peak k)⟩
  | false=>
    obtain ⟨nn,ww,pp,_⟩:=close_resources (k+1) (Examples.permissive k).newClause
    have n' : nodes (store (Examples.permissive k).newClause)=nodes (store (Examples.permissive k))+1 := rfl
    have w' : width (store (Examples.permissive k).newClause) ≤ k+1 := by
      change max (0+(k+1)) (width (store (Examples.permissive k))) ≤ _; simp [w]
    exact ⟨by change nodes (store (Examples.close (k+1) (Examples.permissive k).newClause)) ≤ _; omega,ww.trans w',pp.trans ((clause_peak _).trans (Examples.permissive_peak _))⟩

theorem closed_work (k : ℕ) (b : Bool) :
    2^k ≤ (Work.read (store (closed k b))).work ∧
    (read (store (closed k b))).work ≤ (5*k+3)*(440*(k+2)^3*3^4)+18 := by
  obtain ⟨n,w,peak⟩:=closed_bounds k b
  constructor
  · have keep : (Work.report (store (Examples.permissive k))).work ≤ (Work.report (store (closed k b))).work := by
      cases b with
      | true=>exact (close_resources k (Examples.permissive k)).2.2.2
      | false=>
        have first : (Work.report (store (Examples.permissive k))).work ≤
            (Work.report (store (Examples.permissive k).newClause)).work := by
          change _ ≤ (Work.report (store (Examples.permissive k))).work+_+_; omega
        exact first.trans (close_resources (k+1) (Examples.permissive k).newClause).2.2.2
    exact ((same_term k).1.trans keep).trans (Nat.le_add_right _ _)
  · have h:=polynomial (store (closed k b)) (k+1) 2 w (by simpa using peak)
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ n) _)

end PhysicalPnp.IncidenceBag.Work.Pruned
