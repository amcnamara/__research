import PhysicalPnp.ClauseProductTrapPath
import PhysicalPnp.ClauseProductMean

/-! The actual expected number of violated CNF clauses under independent
Bernoulli bits. A doubled equality on a path pays twice its mismatch
probability. This gives a strict obstruction to block descent inside the
bias box, even though its best corner and the unique model are explicit. -/
namespace PhysicalPnp.ClauseProductTrap

open ClauseProductMean (bitMass clause mean)
open LocalReferenceSpin (Formula)

def flat (n : ℕ) (r : ℚ) (_ : Fin (n+1)) := r

private theorem append (F G : Formula n) (p : Fin n→ℚ) :
    mean (F++G) p=mean F p+mean G p := by simp [mean]

private theorem link_mean (i : Fin n) (p : Fin (n+1)→ℚ) :
    mean (WarmEqualityChain.link i) p=mismatch (p i.castSucc) (p i.succ) := by
  have ne : i.castSucc≠i.succ := fun eq=>by have h:=congrArg Fin.val eq; simp at h
  simp [WarmEqualityChain.link,mean,ClauseProductMean.pair p _ _ _ _ ne,bitMass,mismatch]
  ring

theorem mean_path (n : ℕ) (p : Fin (n+1)→ℚ) : mean (formula n) p=objective p := by
  have each (l : List (Fin n)) : mean (l.flatMap doubled) p=
      2*(l.map (fun i=>mismatch (p i.castSucc) (p i.succ))).sum := by
    induction l with
    | nil => simp [mean]
    | cons i l ih =>
      rw [List.flatMap_cons,append,ih,doubled,append,link_mean]
      simp only [List.map_cons,List.sum_cons]
      ring
  have eq : LocalCNF.each (fun i : Fin n=>doubled i) = (List.finRange n).flatMap doubled := by
    simp [LocalCNF.each,List.ofFn_eq_map,List.flatMap_def]
  rw [formula,append,eq,each,←List.ofFn_eq_map,List.sum_ofFn]
  simp [objective,mean,ClauseProductMean.unit,bitMass]

theorem face_bound (n : ℕ) (ε : ℚ) (cold : ε≤1/4) (p : Fin (n+1)→ℚ)
    (box : ∀ i, ε≤p i ∧ p i≤1-ε) (fixed : ∃i,p i=ε) (j : Fin (n+1)) :
    (1-4*ε)*(p j-ε) ≤ mean (formula n) p-mean (formula n) (flat n ε) := by
  simpa only [mean_path,flat] using face_objective ε cold p box fixed j

theorem face_strict (n : ℕ) (ε : ℚ) (cold : ε<1/4) (p : Fin (n+1)→ℚ)
    (box : ∀ i, ε≤p i ∧ p i≤1-ε) (fixed : ∃i,p i=ε) (changed : ∃ j,p j≠ε) :
    mean (formula n) (flat n ε)<mean (formula n) p := by
  obtain ⟨j,diff⟩ := changed
  have pos := mul_pos (show 0<1-4*ε by linarith) (sub_pos.mpr (lt_of_le_of_ne (box j).1 diff.symm))
  linarith [face_bound n ε cold.le p box fixed j]

theorem coordinated (n : ℕ) (ε : ℚ) :
    mean (formula n) (flat n (1-ε)) = mean (formula n) (flat n ε) - (1-2*ε) := by
  simpa only [mean_path,flat] using coordinated_objective n ε

theorem high_minimum (n : ℕ) (ε : ℚ) (cold : ε≤1/2) (p : Fin (n+1)→ℚ)
    (box : ∀ i, ε≤p i ∧ p i≤1-ε) : mean (formula n) (flat n (1-ε))≤mean (formula n) p := by
  have edges : (n:ℚ)*mismatch ε ε ≤ ∑ i : Fin n,mismatch (p i.castSucc) (p i.succ) := by
    calc
      _ = ∑ _ : Fin n,mismatch ε ε := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have e := edge_bound ε _ _ (box i.castSucc).1 (box i.castSucc).2 (box i.succ).1 (box i.succ).2
        have nn := mul_nonneg (show 0≤1-2*ε by linarith) (abs_nonneg (p i.castSucc-p i.succ))
        linarith
  rw [coordinated,mean_path,mean_path]
  unfold flat
  rw [flat_objective,objective]
  linarith [(box 0).2]

def corner (n : ℕ) (ε : ℚ) (preferred : Fin (n+1)→Bool) (i : Fin (n+1)) :=
  if preferred i then 1-ε else ε

theorem proper_flip (n : ℕ) (preferred : Fin (n+1)→Bool) (fixed : ∃i,preferred i=false)
    (changed : ∃j,preferred j=true) :
    mean (formula n) (flat n (1/8))+3/8≤mean (formula n) (corner n (1/8) preferred) := by
  obtain ⟨i,hi⟩ := fixed
  obtain ⟨j,hj⟩ := changed
  have box (v : Fin (n+1)) : 1/8≤corner n (1/8) preferred v ∧ corner n (1/8) preferred v≤1-1/8 := by
    cases hv : preferred v <;> norm_num [corner,hv]
  have gap := face_bound n (1/8) (by norm_num) _ box ⟨i,by simp [corner,hi]⟩ j
  norm_num [corner,hj] at gap
  linarith

theorem first_gap (n : ℕ) (ε : ℚ) :
    mean (formula (n+1)) (first n ε)-mean (formula (n+1)) (flat (n+1) ε)=(1-2*ε)*(1-4*ε) := by
  simpa only [mean_path,flat] using first_objective n ε

theorem threshold (n : ℕ) (ε : ℚ) (ordered : ε<1/2) :
    mean (formula (n+1)) (first n ε)<mean (formula (n+1)) (flat (n+1) ε) ↔ 1/4<ε := by
  rw [←sub_neg,first_gap]
  have hp : 0<1-2*ε := by linarith
  constructor
  · intro h
    by_contra! cold
    exact (not_lt_of_ge (mul_nonneg hp.le (show 0≤1-4*ε by linarith))) h
  · intro h
    exact mul_neg_of_pos_of_neg hp (by linarith)

theorem eighth (n : ℕ) :
    mean (formula (n+1)) (first n (1/8))-mean (formula (n+1)) (flat (n+1) (1/8))=3/8 ∧
    mean (formula (n+1)) (flat (n+1) (7/8))=mean (formula (n+1)) (flat (n+1) (1/8))-3/4 := by
  constructor
  · rw [first_gap]; norm_num
  · convert coordinated (n+1) (1/8) using 1 <;> norm_num

private theorem local_edge (ε r p q : ℚ) (h₁ : ε≤p ∧ p≤r) (h₂ : ε≤q ∧ q≤r) :
    (1-ε-r)*((p-ε)+(q-ε))≤mismatch p q-mismatch ε ε := by
  unfold mismatch
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁.1) (sub_nonneg.mpr h₂.2),
    mul_nonneg (sub_nonneg.mpr h₂.1) (sub_nonneg.mpr h₁.2)]

/-- Every vertex belongs to an edge once the path has at least two vertices. -/
private theorem incident (d : Fin (n+2)→ℚ) (nonneg : ∀ i,0≤d i) (j : Fin (n+2)) :
    d j ≤ ∑ e : Fin (n+1),(d e.castSucc+d e.succ) := by
  have one (e : Fin (n+1)) : d e.castSucc+d e.succ ≤ ∑ i : Fin (n+1),(d i.castSucc+d i.succ) :=
    Finset.single_le_sum (f:=fun i : Fin (n+1)=>d i.castSucc+d i.succ)
      (fun i _=>add_nonneg (nonneg _) (nonneg _)) (Finset.mem_univ e)
  induction j using Fin.cases with
  | zero => exact (le_add_of_nonneg_right (nonneg _)).trans (one 0)
  | succ i => exact (le_add_of_nonneg_left (nonneg _)).trans (one i)

/-- A sufficiently small box traps moves even when every coordinate changes at
once. The estimate is uniform in the length of a nontrivial path. -/
theorem local_box (n : ℕ) (ε r : ℚ) (small : ε+r≤1/2) (p : Fin (n+2)→ℚ)
    (box : ∀ i,ε≤p i ∧ p i≤r) (j : Fin (n+2)) :
    (1-2*(ε+r))*(p j-ε) ≤ mean (formula (n+1)) p-mean (formula (n+1)) (flat (n+1) ε) := by
  let d (i : Fin (n+2)) := p i-ε
  let S := ∑ e : Fin (n+1),(d e.castSucc+d e.succ)
  have above (k : Fin (n+2)) : d k≤S :=
    incident d (fun i=>sub_nonneg.mpr (box i).1) k
  have edges : (1-ε-r)*S≤
      (∑ i : Fin (n+1),mismatch (p i.castSucc) (p i.succ))-(n+1:ℕ)*mismatch ε ε := by
    calc
      _ = ∑ i : Fin (n+1),(1-ε-r)*(d i.castSucc+d i.succ) := Finset.mul_sum ..
      _ ≤ ∑ i : Fin (n+1),(mismatch (p i.castSucc) (p i.succ)-mismatch ε ε) :=
        Finset.sum_le_sum fun i _=>local_edge ε r _ _ (box _) (box _)
      _ = _ := by simp [Finset.sum_sub_distrib]
  have mult := mul_le_mul_of_nonneg_left (above j) (show 0≤1-2*(ε+r) by linarith)
  have root := above 0
  change p 0-ε≤S at root
  change (1-2*(ε+r))*(p j-ε)≤(1-2*(ε+r))*S at mult
  rw [mean_path,mean_path]
  unfold flat
  rw [flat_objective,objective]
  linarith

theorem boundary (n : ℕ) (p : Fin (n+2)→ℚ) (box : ∀ i,1/8≤p i ∧ p i≤1/4)
    (reached : ∃i,p i=1/4) :
    mean (formula (n+1)) (flat (n+1) (1/8))+1/32≤mean (formula (n+1)) p := by
  obtain ⟨i,hit⟩ := reached
  have bound := local_box n (1/8) (1/4) (by norm_num) p box i
  rw [hit] at bound
  linarith

end PhysicalPnp.ClauseProductTrap
