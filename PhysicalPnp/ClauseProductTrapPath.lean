import PhysicalPnp.WarmEqualityChain
import PhysicalPnp.EqualityChainCut

/-! A path of n equality checks, each paid twice, and a positive pin at its
first vertex. This section gives its unique model and a total-variation
inequality for arbitrary rational Bernoulli parameters on the path. -/
namespace PhysicalPnp.ClauseProductTrap

open LocalReferenceSpin (Formula)
open Std.Sat

def doubled (i : Fin n) := WarmEqualityChain.link i ++ WarmEqualityChain.link i
def formula (n : ℕ) : Formula (n+1) :=
  [[(0,true)]] ++ LocalCNF.each (fun i : Fin n=>doubled i)

theorem model_iff (n : ℕ) (x : Fin (n+1)→Bool) :
    (formula n).eval x=true ↔ x=fun _=>true := by
  have eq : (formula n).eval x=true ↔ x 0=true ∧ ∀ i : Fin n,x i.castSucc=x i.succ := by
    rw [formula,CNF.eval_append,Bool.and_eq_true,LocalCNF.eval_each]
    simp [CNF.Clause.eval,doubled,CNF.eval_append,WarmEqualityChain.link_eval]
  rw [eq]
  constructor
  · rintro ⟨root,edges⟩
    funext i
    induction i using Fin.induction with
    | zero => exact root
    | succ i ih => exact (edges i).symm.trans ih
  · rintro rfl
    simp

theorem physical_cut (n : ℕ) :
    IsingImprovement.weight (formula n) (EqualityChainCut.candidate (formula n) (fun _=>true)) = -2 := by
  rw [EqualityChainCut.candidate_weight,(EqualityChainCut.zero_violations ..).mpr ((model_iff ..).mpr rfl)]
  decide

theorem size (n : ℕ) : (formula n).length=1+4*n ∧ LocalReferenceSpin.literalCount (formula n)=1+8*n := by
  have cl (l : List (Fin n)) : (l.flatMap doubled).length=4*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp [List.flatMap_cons,ih,doubled,WarmEqualityChain.link,Nat.mul_succ,add_comm]
      omega
  have lits (l : List (Fin n)) : LocalReferenceSpin.literalCount (l.flatMap doubled)=8*l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change 2+(2+(2+(2+LocalReferenceSpin.literalCount (l.flatMap doubled)))) = 8*(l.length+1)
      rw [ih,Nat.mul_succ]
      omega
  have all : LocalCNF.each (fun i : Fin n=>doubled i)=(List.finRange n).flatMap doubled := by
    simp [LocalCNF.each,List.ofFn_eq_map,List.flatMap_def]
  rw [formula,all]
  constructor
  · change ((List.finRange n).flatMap doubled).length+1=_
    rw [cl,List.length_finRange];omega
  · change 1+LocalReferenceSpin.literalCount ((List.finRange n).flatMap doubled)=_
    rw [lits,List.length_finRange]

def mismatch (p q : ℚ) := p+q-2*p*q

def variation (p : Fin (n+1)→ℚ) := ∑ i : Fin n,|p i.castSucc-p i.succ|

private theorem variation_nonneg (p : Fin (n+1)→ℚ) : 0≤variation p :=
  Finset.sum_nonneg (fun _ _=>abs_nonneg _)

theorem path_distance (p : Fin (n+1)→ℚ) (i j : Fin (n+1)) : |p i-p j|≤variation p := by
  induction n with
  | zero =>
    have eq : i=j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    rw [eq,sub_self,abs_zero]
    exact variation_nonneg p
  | succ n ih =>
    let old (i : Fin (n+1)) := p i.castSucc
    let k := Fin.last n
    let last := Fin.last (n+1)
    have divide : variation p=variation old+|old k-p last| := by
      unfold variation
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [divide]
    have toLast (i : Fin (n+1)) : |p i.castSucc-p last|≤variation old+|old k-p last| :=
      (abs_sub_le (old i) (old k) (p last)).trans (add_le_add_right (ih old i k) _)
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rw [sub_self,abs_zero]; exact add_nonneg (variation_nonneg _) (abs_nonneg _)
      | cast j => rw [abs_sub_comm]; exact toLast j
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact toLast i
      | cast j => exact (ih old i j).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem edge_bound (ε p q : ℚ) (pLo : ε≤p) (pHi : p≤1-ε) (qLo : ε≤q) (qHi : q≤1-ε) :
    (1-2*ε)*|p-q|≤mismatch p q-mismatch ε ε := by
  unfold mismatch
  rcases le_total q p with qp|pq
  · rw [abs_of_nonneg (sub_nonneg.mpr qp)]
    nlinarith [mul_nonneg (sub_nonneg.mpr qLo) (sub_nonneg.mpr pHi)]
  · rw [abs_of_nonpos (sub_nonpos.mpr pq)]
    nlinarith [mul_nonneg (sub_nonneg.mpr pLo) (sub_nonneg.mpr qHi)]

def objective (p : Fin (n+1)→ℚ) := 1-p 0+2*∑ i : Fin n,mismatch (p i.castSucc) (p i.succ)

theorem flat_objective (n : ℕ) (q : ℚ) :
    objective (fun _ : Fin (n+1)=>q) = 1-q+2*n*mismatch q q := by
  simp [objective]; ring

theorem face_objective (ε : ℚ) (cold : ε≤1/4) (p : Fin (n+1)→ℚ)
    (box : ∀ i, ε≤p i ∧ p i≤1-ε) (fixed : ∃i,p i=ε) (j : Fin (n+1)) :
    (1-4*ε)*(p j-ε) ≤ objective p-objective (fun _ : Fin (n+1)=>ε) := by
  obtain ⟨i,atBase⟩ := fixed
  have spread (k : Fin (n+1)) : p k-ε≤variation p :=
    (le_abs_self _).trans (by simpa [atBase] using path_distance p k i)
  have edges : (1-2*ε)*variation p≤
      (∑ i : Fin n,mismatch (p i.castSucc) (p i.succ))-n*mismatch ε ε := by
    calc
      _ = ∑ i : Fin n,(1-2*ε)*|p i.castSucc-p i.succ| := Finset.mul_sum ..
      _ ≤ ∑ i : Fin n,(mismatch (p i.castSucc) (p i.succ)-mismatch ε ε) :=
        Finset.sum_le_sum fun i _=>edge_bound ε _ _ (box _).1 (box _).2 (box _).1 (box _).2
      _ = _ := by simp [Finset.sum_sub_distrib]
  have mult := mul_le_mul_of_nonneg_left (spread j) (show 0≤1-4*ε by linarith)
  rw [flat_objective,objective]
  linarith [spread 0]

theorem coordinated_objective (n : ℕ) (ε : ℚ) :
    objective (fun _ : Fin (n+1)=>1-ε)=objective (fun _ : Fin (n+1)=>ε)-(1-2*ε) := by
  simp only [flat_objective,mismatch]
  ring

/-- Raise only the first probability, leaving every other variable at ε. -/
def first (n : ℕ) (ε : ℚ) (j : Fin (n+2)) : ℚ := if j=0 then 1-ε else ε

theorem first_objective (n : ℕ) (ε : ℚ) :
    objective (first n ε)-objective (fun _ : Fin (n+2)=>ε)=(1-2*ε)*(1-4*ε) := by
  rw [flat_objective,objective,Fin.sum_univ_succ]
  have left (i : Fin n) : first n ε i.succ.castSucc=ε := by
    simp [first,Fin.succ_ne_zero,←Fin.succ_castSucc]
  simp [first,left,mismatch]
  ring

end PhysicalPnp.ClauseProductTrap
