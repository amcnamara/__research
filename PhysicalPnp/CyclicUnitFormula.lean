import PhysicalPnp.MaskedUnitFormula
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A bounded-occurrence cyclic formula. Each block uses its two successor
data variables as selectors. All four sign combinations make its violation
count independent of the successor values. -/
namespace PhysicalPnp.CyclicUnitFormula

open LocalReferenceSpin (Formula)
open Std.Sat
open scoped Polynomial

def next (i : Fin n) := finRotate n i

def clause (i : Fin n) (want b d : Bool) : CNF.Clause (Fin n) :=
  [(i,want),(next i,b),(next (next i),d)]

def block (i : Fin n) (want : Bool) : Formula n :=
  [clause i want false false, clause i want false true,
   clause i want true false, clause i want true true]

def signed (want : Fin n → Bool) : Formula n :=
  (List.finRange n).flatMap (fun i => block i (want i))

theorem mem_block (i : Fin n) (w : Bool) (c : CNF.Clause (Fin n)) :
    c ∈ block i w ↔ ∃ b d, c = clause i w b d := by
  simp [block,Bool.exists_bool,or_assoc]

theorem mem_signed (want : Fin n → Bool) (c : CNF.Clause (Fin n)) :
    c ∈ signed want ↔ ∃ i b d, c = clause i (want i) b d := by simp [signed,mem_block]

theorem clause_count (want : Fin n → Bool) : (signed want).length = 4*n := by
  simp [signed,List.length_flatMap,block,List.map_const',Nat.mul_comm]

theorem clauses_distinct (want : Fin n → Bool) : (signed want).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    simp [block,clause]
  · apply (List.nodup_finRange n).imp
    intro i j ne c hi hj
    obtain ⟨b,d,rfl⟩ := (mem_block ..).mp hi
    obtain ⟨b',d',eq⟩ := (mem_block ..).mp hj
    exact ne (congrArg (fun l : CNF.Clause (Fin n) => (l.headD (i,false)).1) eq)

private theorem step_val (i : Fin n) :
    (next i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [next, coe_finRotate]
    by_cases h : i = Fin.last m
    · subst i; simp
    · have low : i.val+1 < m+1 := by
        have ne : i.val ≠ m := fun eq => h (Fin.ext (by simpa using eq))
        omega
      simp [h,low]

private theorem distinct (three : 3≤n) (i : Fin n) :
    i ≠ next i ∧ i ≠ next (next i) ∧ next i ≠ next (next i) := by
  have h := step_val i
  have j := step_val (next i)
  simp only [ne_eq,Fin.ext_iff]
  split_ifs at h j <;> omega

theorem clause_shape (want : Fin n → Bool) (three : 3≤n) {c : CNF.Clause (Fin n)}
    (hc : c ∈ signed want) : c.length = 3 ∧ (c.map Prod.fst).Nodup := by
  obtain ⟨i,b,d,rfl⟩ := (mem_signed ..).mp hc
  obtain ⟨h,j,k⟩ := distinct three i
  simp [clause,h,j,k]

theorem no_tautology (want : Fin n → Bool) (three : 3≤n) {c : CNF.Clause (Fin n)}
    (hc : c ∈ signed want) (i : Fin n) : ¬ ((i,true) ∈ c ∧ (i,false) ∈ c) := by
  rintro ⟨yes,no⟩
  have eq := List.inj_on_of_nodup_map (clause_shape want three hc).2 yes no rfl
  exact Bool.noConfusion (congrArg Prod.snd eq)

private theorem predecessor_missing (four : 4≤n) (i : Fin n) :
    (finRotate n).symm i ∉ [i,next i,next (next i)] := by
  have p := step_val ((finRotate n).symm i)
  rw [show next ((finRotate n).symm i)=i from (finRotate n).apply_symm_apply i] at p
  have h := step_val i
  have j := step_val (next i)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff]
  split_ifs at p h j <;> omega

/-- At four or more variables no two different clause records are equal
even after permuting their literals. -/
theorem perm_implies_eq (want : Fin n → Bool) (four : 4≤n) {c e : CNF.Clause (Fin n)}
    (hc : c ∈ signed want) (he : e ∈ signed want) (perm : c.Perm e) : c=e := by
  obtain ⟨i,b,d,rfl⟩ := (mem_signed ..).mp hc
  obtain ⟨j,b',d',rfl⟩ := (mem_signed ..).mp he
  have keys (v : Fin n) : v ∈ [i,next i,next (next i)] ↔ v ∈ [j,next j,next (next j)] :=
    (perm.map Prod.fst).mem_iff
  have inside : i=j ∨ i=next j ∨ i=next (next j) := by simpa using (keys i).mp (by simp)
  have eq : i=j := by
    rcases inside with ok | one | two
    · exact ok
    · exact (predecessor_missing four i ((keys _).mpr (by simp [one,next]))).elim
    · exact (predecessor_missing four i ((keys _).mpr (by simp [two,next]))).elim
  subst j
  obtain ⟨h₁,h₂,h₃⟩ := distinct (by omega : 3≤n) i
  have second := perm.mem_iff.mp (show (next i,b) ∈ clause i (want i) b d from by simp [clause])
  have third := perm.mem_iff.mp (show (next (next i),d) ∈ clause i (want i) b d from by simp [clause])
  have sb : b=b' := by simpa [clause,h₁.symm,h₃] using second
  have sd : d=d' := by simpa [clause,h₂.symm,h₃.symm] using third
  simp [sb,sd]

theorem both_signs (want : Fin n → Bool) (v : Fin n) (b : Bool) :
    ∃ c ∈ signed want, (v,b) ∈ c := by
  let j := (finRotate n).symm v
  exact ⟨clause j (want j) b false,(mem_signed ..).mpr ⟨j,b,false,rfl⟩,
    by simp [clause,j,next]⟩

def occurrences (F : Formula n) (v : Fin n) := (F.flatMap (fun c => c.map Prod.fst)).count v

private theorem sum_blocks (want : Fin n → Bool) (f : Formula n → ℕ) (zero : f []=0)
    (app : ∀ A B, f (A++B)=f A+f B) : f (signed want) = ∑ i, f (block i (want i)) := by
  have tally (is : List (Fin n)) : f (is.flatMap (fun i=>block i (want i))) =
      (is.map (fun i=>f (block i (want i)))).sum := by
    induction is with
    | nil => exact zero
    | cons i is ih => simp [app,ih]
  rw [signed,tally,← List.ofFn_eq_map,List.sum_ofFn]

private theorem perm_count (p : Equiv.Perm (Fin n)) (v : Fin n) (k : ℕ) :
    (∑ i, if p i=v then k else 0) = k := by
  rw [Equiv.sum_comp p (fun j => if j=v then k else 0)]
  simp

private theorem block_occurrences (i v : Fin n) (w : Bool) :
    occurrences (block i w) v = (if i=v then 4 else 0) + (if next i=v then 4 else 0) +
      (if next (next i)=v then 4 else 0) := by
  simp [occurrences,block,clause,List.count_cons,beq_iff_eq]
  split_ifs <;> omega

/-- Count positions in the public literal lists, including every repeated occurrence. -/
theorem occurrences_eq (want : Fin n → Bool) (v : Fin n) : occurrences (signed want) v = 12 := by
  rw [sum_blocks want (fun F=>occurrences F v) rfl (by simp [occurrences])]
  simp only [block_occurrences,Finset.sum_add_distrib]
  rw [show (∑ i : Fin n, if next i=v then 4 else 0 : ℕ)=4 from perm_count (finRotate n) v 4,
    show (∑ i : Fin n, if next (next i)=v then 4 else 0 : ℕ)=4 from
      perm_count ((finRotate n).trans (finRotate n)) v 4]
  simp

def literalCount (F : Formula n) (v : Fin n) (b : Bool) := F.flatten.count (v,b)

private theorem block_literalCount (i v : Fin n) (w b : Bool) :
    literalCount (block i w) v b = (if i=v ∧ w=b then 4 else 0) +
      (if next i=v then 2 else 0) + (if next (next i)=v then 2 else 0) := by
  cases w <;> cases b <;> simp [literalCount,block,clause,List.count_cons] <;> split_ifs <;> omega

/-- The two selector roles contribute two copies of each polarity apiece.
The data role contributes four copies of the prescribed bit. -/
theorem literal_count (want : Fin n → Bool) (v : Fin n) (b : Bool) :
    literalCount (signed want) v b = if want v=b then 8 else 4 := by
  rw [sum_blocks want (fun F=>literalCount F v b) rfl (by simp [literalCount])]
  simp only [block_literalCount,Finset.sum_add_distrib]
  rw [show (∑ i : Fin n, if next i=v then 2 else 0 : ℕ)=2 from perm_count (finRotate n) v 2,
    show (∑ i : Fin n, if next (next i)=v then 2 else 0 : ℕ)=2 from
      perm_count ((finRotate n).trans (finRotate n)) v 2]
  simp only [ite_and,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  split <;> rfl

def majority (F : Formula n) (v : Fin n) : Bool := decide (literalCount F v false < literalCount F v true)

theorem majority_recovers (want : Fin n → Bool) : majority (signed want) = want := by
  funext i
  cases b : want i <;> simp [majority,literal_count,b]

/-- Resolving the two clauses with opposite third literals leaves their common pair. -/
theorem resolve_pair (i : Fin n) (w b : Bool) (a : Fin n → Bool) :
    ((clause i w b false).eval a && (clause i w b true).eval a) =
      ((a i == w) || (a (next i) == b)) := by
  cases hi : a i <;> cases hj : a (next i) <;> cases hk : a (next (next i)) <;>
    cases w <;> cases b <;> simp [clause,CNF.Clause.eval,hi,hj,hk]

/-- A second Boolean resolution recovers the prescribed unit. -/
theorem resolve_block (i : Fin n) (w : Bool) (a : Fin n → Bool) :
    (block i w).eval a = (a i == w) := by
  change (_ && (_ && (_ && (_ && true)))) = _
  rw [Bool.and_true,← Bool.and_assoc,resolve_pair,resolve_pair]
  cases hi : a i <;> cases hj : a (next i) <;> cases w <;> rfl

theorem block_violations (i : Fin n) (w : Bool) (a : Fin n → Bool) :
    EqualityChainCut.violations (block i w) a = if a i == w then 0 else 1 := by
  cases hi : a i <;> cases hj : a (next i) <;> cases hk : a (next (next i)) <;>
    cases w <;> simp [EqualityChainCut.violations,block,clause,CNF.Clause.eval,hi,hj,hk]

theorem violations (want a : Fin n → Bool) :
    EqualityChainCut.violations (signed want) a = SpectralUnitLower.badCount n (fun i => a i == want i) := by
  have tally (is : List (Fin n)) :
      EqualityChainCut.violations (is.flatMap (fun i=>block i (want i))) a =
        (is.map (fun i=>a i == want i)).count false := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      have app (A B : Formula n) : EqualityChainCut.violations (A++B) a =
          EqualityChainCut.violations A a + EqualityChainCut.violations B a := by
        simp [EqualityChainCut.violations]
      cases h : a i == want i <;>
        simp [List.flatMap_cons,app,block_violations,ih,List.count_cons,h,Nat.add_comm]
  simpa [signed,SpectralUnitLower.badCount,List.ofFn_eq_map] using tally (List.finRange n)

private theorem through_clause (F : Formula n) {c : CNF.Clause (Fin n)} (hc : c ∈ F) {i j : Fin n}
    (hi : i ∈ c.map Prod.fst) (hj : j ∈ c.map Prod.fst) :
    (MaskedUnitFormula.incidence F).Reachable (.inl i) (.inl j) := by
  obtain ⟨q,hq⟩ := List.get_of_mem hc
  have left : (MaskedUnitFormula.incidence F).Adj (.inl i) (.inr q) := by
    change i ∈ (F.get q).map Prod.fst
    rwa [hq]
  have right : (MaskedUnitFormula.incidence F).Adj (.inr q) (.inl j) := by
    change j ∈ (F.get q).map Prod.fst
    rwa [hq]
  exact left.reachable.trans right.reachable

theorem connected (want : Fin n → Bool) (hn : 0<n) :
    (MaskedUnitFormula.incidence (signed want)).Connected := by
  cases n with
  | zero => omega
  | succ m =>
    let G := MaskedUnitFormula.incidence (signed want)
    have link (i : Fin (m+1)) : G.Reachable (.inl i) (.inl (next i)) :=
      through_clause (signed want) ((mem_signed want (clause i (want i) false false)).mpr
        ⟨i,false,false,rfl⟩) (by simp [clause]) (by simp [clause])
    have reach (k : ℕ) (hk : k<m+1) : G.Reachable (.inl 0) (.inl ⟨k,hk⟩) := by
      induction k with
      | zero => exact .rfl
      | succ k ih =>
        have short : k<m := by omega
        have edge := link ⟨k,by omega⟩
        rw [next,finRotate_of_lt short] at edge
        exact (ih (by omega)).trans edge
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨.inl 0,?_⟩
    rintro (i|q)
    · exact reach i.val i.isLt
    · obtain ⟨i,b,d,hc⟩ := (mem_signed ..).mp (List.get_mem (signed want) q)
      have incident : G.Adj (.inl i) (.inr q) := by
        change i ∈ ((signed want).get q).map Prod.fst
        rw [hc]
        simp [clause]
      exact (reach i.val i.isLt).trans incident.reachable

theorem model_iff (want a : Fin n → Bool) : (signed want).eval a=true ↔ a=want := by
  rw [← HotReadout.violations_zero]
  change EqualityChainCut.violations (signed want) a=0 ↔ _
  simp [violations,SpectralUnitLower.badCount,List.count_eq_zero,List.mem_ofFn,funext_iff]

theorem sum_observable {R : Type*} [AddCommMonoid R] (want : Fin n → Bool) (f : ℕ → R) :
    (∑ a : Fin n → Bool, f (EqualityChainCut.violations (signed want) a)) =
      ∑ a : Fin n → Bool, f (EqualityChainCut.violations (SpectralUnitLower.units n) a) := by
  simpa [violations,SpectralUnitLower.violations_units] using MaskedUnitFormula.sum_mismatches want f

theorem score_eq (want : Fin n → Bool) (p : ℚ[X]) :
    ClauseSpectralSearch.polynomialScore (signed want) p = SpectralUnitLower.trace n p :=
  sum_observable want (fun u => (1-(u:ℚ))*(p.eval (u:ℚ))^2)

theorem search_budget (want : Fin n → Bool) (d : ℕ) :
    (∃ a, ClauseSpectralSearch.witness (signed want) d = some a) ↔ n/2 ≤ d := by
  rw [ClauseSpectralSearch.recognizes]
  simp only [score_eq]
  exact SpectralUnitUpper.degree_budget n d

/-- The uniform moment search on the original public clause records. -/
theorem search_output (want : Fin n → Bool) (d : ℕ) :
    ClauseSpectralSearch.witness (signed want) d = if n/2≤d then some want else none := by
  by_cases h : n/2≤d
  · obtain ⟨a,found⟩ := (search_budget want d).mpr h
    have eq := (model_iff want a).mp (ClauseSpectralSearch.sound _ _ _ found)
    simpa only [if_pos h,eq] using found
  · rw [if_neg h]
    cases found : ClauseSpectralSearch.witness (signed want) d with
    | none => rfl
    | some a => exact (h ((search_budget ..).mp ⟨a,found⟩)).elim

theorem affine_recognized (want : Fin n → Bool) : ClauseEnergyPolynomial.affine? (signed want) = true := by
  apply ClauseEnergyPolynomial.signed_sites (signed want) 0 id want
  intro a
  simp [violations,MaskedUnitFormula.sum_bad]

/-- The collected public polynomial yields the unique model on the same records. -/
theorem affine_solve (want : Fin n → Bool) : ClauseEnergyPolynomial.solve (signed want) = .found want := by
  have aff := (ClauseEnergyPolynomial.affine_iff _).mp (affine_recognized want)
  obtain ⟨a,found⟩ := (ClauseEnergyPolynomial.complete_on_affine _ aff).1.mpr
    ⟨want,(model_iff ..).mpr rfl⟩
  have eq := (model_iff want a).mp (ClauseEnergyPolynomial.found_sound _ _ found)
  simpa [eq] using found

theorem cut_weight (want : Fin n → Bool) :
    IsingImprovement.weight (signed want) (EqualityChainCut.candidate (signed want) want) = -2 :=
  ClauseEnergyPolynomial.found_cut _ _ (affine_solve want)

end PhysicalPnp.CyclicUnitFormula
