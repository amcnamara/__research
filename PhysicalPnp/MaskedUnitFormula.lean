import PhysicalPnp.SpectralUnitUpper
import PhysicalPnp.ClauseEnergyPolynomial
import PhysicalPnp.ClauseSpectralSearch
import Mathlib.Combinatorics.SimpleGraph.Path

/-! Expand each prescribed data bit into four genuinely ternary clauses using
the same two selector variables throughout the formula. Each incorrect bit
violates exactly one clause, for every choice of selectors. -/
namespace PhysicalPnp.MaskedUnitFormula

open LocalReferenceSpin (Formula)
open Std.Sat
open scoped Polynomial

def y (n : ℕ) : Fin (n+2) := 0
def z (n : ℕ) : Fin (n+2) := (0 : Fin (n+1)).succ
def data (i : Fin n) : Fin (n+2) := i.succ.succ

def clause (i : Fin n) (wanted by_ bz : Bool) : CNF.Clause (Fin (n+2)) :=
  [(data i,wanted),(y n,by_),(z n,bz)]

def block (i : Fin n) (wanted : Bool) : Formula (n+2) :=
  [clause i wanted false false, clause i wanted false true,
   clause i wanted true false, clause i wanted true true]

def signed (want : Fin n → Bool) : Formula (n+2) :=
  (List.finRange n).flatMap (fun i => block i (want i))

def formula (n : ℕ) := signed (fun _ : Fin n => true)

theorem mem_block (c : CNF.Clause (Fin (n+2))) (i : Fin n) (wanted : Bool) :
    c ∈ block i wanted ↔ ∃ b d : Bool, c = clause i wanted b d := by
  simp [block,Bool.exists_bool,or_assoc]

theorem mem_signed (want : Fin n → Bool) (c : CNF.Clause (Fin (n+2))) :
    c ∈ signed want ↔ ∃ i b d, c = clause i (want i) b d := by
  simp [signed,mem_block]

theorem clause_count (want : Fin n → Bool) : (signed want).length = 4*n := by
  have len (is : List (Fin n)) :
      (is.flatMap (fun i => block i (want i))).length = 4*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
      change 4+4*is.length = 4*is.length+4
      omega
  simpa [signed] using len (List.finRange n)

theorem clauses_distinct (want : Fin n → Bool) : (signed want).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    simp [block,clause]
  · apply (List.nodup_finRange n).imp
    intro i j ne c hi hj
    obtain ⟨b,d,rfl⟩ := (mem_block _ _ _).mp hi
    obtain ⟨b',d',eq⟩ := (mem_block _ _ _).mp hj
    have key : i.succ.succ = j.succ.succ := congrArg (fun l => (l.head! : Fin (n+2) × Bool).1) eq
    exact ne (Fin.succ_inj.mp (Fin.succ_inj.mp key))

/-- Every clause lists three distinct names and mentions both shared selectors. -/
theorem clause_shape (want : Fin n → Bool) {c : CNF.Clause (Fin (n+2))} (hc : c ∈ signed want) :
    c.length = 3 ∧ (c.map Prod.fst).Nodup ∧ y n ∈ c.map Prod.fst ∧ z n ∈ c.map Prod.fst := by
  obtain ⟨i,b,d,rfl⟩ := (mem_signed want c).mp hc
  simp [clause,data,y,z,Fin.ext_iff]

theorem no_tautology (want : Fin n → Bool) {c : CNF.Clause (Fin (n+2))} (hc : c ∈ signed want)
    (i : Fin (n+2)) : ¬ ((i,true) ∈ c ∧ (i,false) ∈ c) := by
  rintro ⟨yes,no⟩
  have eq := List.inj_on_of_nodup_map (clause_shape want hc).2.1 yes no rfl
  exact Bool.noConfusion (congrArg Prod.snd eq)

theorem no_unit (want : Fin n → Bool) {c : CNF.Clause (Fin (n+2))} (hc : c ∈ signed want) :
    c.length ≠ 1 := by rw [(clause_shape want hc).1]; decide

/-- The ordinary bipartite incidence graph, with one vertex per clause position. -/
def incidence (F : Formula v) : SimpleGraph (Fin v ⊕ Fin F.length) where
  Adj
    | .inl i,.inr j => i ∈ F[j].map Prod.fst
    | .inr j,.inl i => i ∈ F[j].map Prod.fst
    | _,_ => False
  symm := by rintro (i|j) (k|l) h <;> exact h
  loopless := by rintro (i|j) h <;> exact h

private theorem appears (want : Fin n → Bool) (hn : 0<n) (v : Fin (n+2)) :
    ∃ c ∈ signed want, v ∈ c.map Prod.fst := by
  have get (i : Fin n) : clause i (want i) false false ∈ signed want :=
    (mem_signed ..).mpr ⟨i,false,false,rfl⟩
  let first : Fin n := ⟨0,hn⟩
  refine Fin.cases ?_ (fun w => Fin.cases ?_ (fun i => ?_) w) v
  · exact ⟨_,get first,by simp [clause,y]⟩
  · exact ⟨_,get first,by simp [clause,z]⟩
  · exact ⟨_,get i,by simp [clause,data]⟩

theorem connected (want : Fin n → Bool) (hn : 0<n) : (incidence (signed want)).Connected := by
  let F := signed want
  have hub (j : Fin F.length) : (incidence F).Reachable (.inr j) (.inl (y n)) :=
    (show (incidence F).Adj (.inr j) (.inl (y n)) from
      (clause_shape want (List.get_mem F j)).2.2.1).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl (y n),?_⟩
  rintro (i|j)
  · obtain ⟨c,hc,hi⟩ := appears want hn i
    obtain ⟨j,hj⟩ := List.get_of_mem hc
    have h : (incidence F).Adj (.inr j) (.inl i) := by
      change i ∈ ((signed want).get j).map Prod.fst
      rw [hj]
      exact hi
    exact (hub j).symm.trans h.reachable
  · exact (hub j).symm

theorem block_violations (i : Fin n) (want : Bool) (a : Fin (n+2) → Bool) :
    EqualityChainCut.violations (block i want) a = if a (data i) == want then 0 else 1 := by
  cases hd : a (data i) <;> cases hy : a (y n) <;> cases hz : a (z n) <;> cases want <;>
    simp [EqualityChainCut.violations,block,clause,CNF.Clause.eval,hd,hy,hz]

theorem violations_signed (want : Fin n → Bool) (a : Fin (n+2) → Bool) :
    EqualityChainCut.violations (signed want) a =
      SpectralUnitLower.badCount n (fun i => a (data i) == want i) := by
  have tally (is : List (Fin n)) :
      EqualityChainCut.violations (is.flatMap (fun i=>block i (want i))) a =
        (is.map (fun i=>a (data i) == want i)).count false := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      have app (A B : Formula (n+2)) : EqualityChainCut.violations (A++B) a =
          EqualityChainCut.violations A a + EqualityChainCut.violations B a := by
        simp [EqualityChainCut.violations]
      cases h : a (data i) == want i <;>
        simp [List.flatMap_cons,app,block_violations,ih,List.count_cons,h,Nat.add_comm]
  simpa [signed,SpectralUnitLower.badCount,List.ofFn_eq_map] using tally (List.finRange n)

theorem violations_formula (n : ℕ) (a : Fin (n+2) → Bool) :
    EqualityChainCut.violations (formula n) a = SpectralUnitLower.badCount n (fun i => a (data i)) := by
  simp [formula,violations_signed]

/-- Matching the prescribed data gives a cut of weight minus two for every
choice of the two selector bits. -/
theorem cut_weight (want : Fin n → Bool) (a : Fin (n+2) → Bool) (matchData : ∀ i, a (data i) = want i) :
    IsingImprovement.weight (signed want) (EqualityChainCut.candidate (signed want) a) = -2 := by
  rw [EqualityChainCut.candidate_weight,violations_signed]
  simp [matchData,SpectralUnitLower.badCount,List.ofFn_const,List.count_replicate]

theorem all_true_cut (n : ℕ) : IsingImprovement.weight (formula n)
    (EqualityChainCut.candidate (formula n) (fun _=>true)) = -2 :=
  cut_weight _ _ (fun _ => rfl)

def assignment (want : Fin n → Bool) (first second : Bool) : Fin (n+2) → Bool :=
  Fin.cons first (Fin.cons second want)

theorem assignment_weight (want : Fin n → Bool) (first second : Bool) :
    IsingImprovement.weight (signed want)
      (EqualityChainCut.candidate (signed want) (assignment want first second)) = -2 :=
  cut_weight _ _ (by intro i; simp [assignment,data])

private theorem sum_tail {R : Type*} [Semiring R] (g : (Fin n → Bool) → R) :
    (∑ a : Fin (n+1) → Bool, g (Fin.tail a)) = 2*∑ d, g d := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun a => g (Fin.tail a)),
    Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ d : Fin n → Bool, g (Fin.tail (Fin.cons true d : Fin (n+1) → Bool))) +
    (∑ d : Fin n → Bool, g (Fin.tail (Fin.cons false d : Fin (n+1) → Bool))) = _
  simp [Fin.tail_cons,two_mul]

private theorem sum_data {R : Type*} [Semiring R] (g : (Fin n → Bool) → R) :
    (∑ a : Fin (n+2) → Bool, g (fun i => a (data i))) = 4 * ∑ d, g d := by
  change (∑ a : Fin (n+2) → Bool, g (Fin.tail (Fin.tail a))) = _
  rw [sum_tail (fun z : Fin (n+1) → Bool => g (Fin.tail z)),sum_tail g,← mul_assoc]
  norm_num

private theorem twice (a b : Bool) : ((a == b) == b) = a := by cases a <;> cases b <;> rfl

private def matchEquiv (want : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun d i := d i == want i
  invFun d i := d i == want i
  left_inv d := funext (fun i => twice (d i) (want i))
  right_inv d := funext (fun i => twice (d i) (want i))

theorem sum_mismatches {R : Type*} [AddCommMonoid R] (want : Fin n → Bool) (f : ℕ → R) :
    (∑ x : Fin n → Bool, f (SpectralUnitLower.badCount n (fun i => x i == want i))) =
      ∑ x, f (SpectralUnitLower.badCount n x) :=
  (matchEquiv want).sum_comp (fun d => f (SpectralUnitLower.badCount n d))

theorem sum_signed {R : Type*} [Semiring R] (want : Fin n → Bool) (f : ℕ → R) :
    (∑ a : Fin (n+2) → Bool, f (EqualityChainCut.violations (signed want) a)) =
      4*∑ d : Fin n → Bool, f (EqualityChainCut.violations (SpectralUnitLower.units n) d) := by
  simp only [violations_signed,SpectralUnitLower.violations_units]
  calc
    _ = 4 * ∑ x, f (SpectralUnitLower.badCount n (matchEquiv want x)) :=
      sum_data (fun x => f (SpectralUnitLower.badCount n (matchEquiv want x)))
    _ = _ := congrArg (4 * ·) (sum_mismatches want f)

theorem sum_observable {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R) :
    (∑ a : Fin (n+2) → Bool, f (EqualityChainCut.violations (formula n) a)) =
      4*∑ d : Fin n → Bool, f (EqualityChainCut.violations (SpectralUnitLower.units n) d) :=
  sum_signed _ _

noncomputable def signedTrace (want : Fin n → Bool) (p : ℚ[X]) : ℚ :=
  ∑ a : Fin (n+2) → Bool, (1-(EqualityChainCut.violations (signed want) a:ℚ)) *
    (p.eval (EqualityChainCut.violations (signed want) a:ℚ))^2

noncomputable def trace (n : ℕ) (p : ℚ[X]) : ℚ := signedTrace (fun _ : Fin n => true) p

theorem signed_trace_eq (want : Fin n → Bool) (p : ℚ[X]) :
    signedTrace want p = 4 * SpectralUnitLower.trace n p :=
  sum_signed want (fun u => (1-(u:ℚ))*(p.eval (u:ℚ))^2)

theorem trace_eq (n : ℕ) (p : ℚ[X]) : trace n p = 4 * SpectralUnitLower.trace n p :=
  signed_trace_eq _ _

theorem signed_degree_budget (want : Fin n → Bool) (d : ℕ) :
    (∃ p : ℚ[X], p.natDegree ≤ d ∧ 0 < signedTrace want p) ↔ n/2 ≤ d := by
  simpa [signed_trace_eq] using SpectralUnitUpper.degree_budget n d

theorem degree_budget (n d : ℕ) :
    (∃ p : ℚ[X], p.natDegree ≤ d ∧ 0 < trace n p) ↔ n/2 ≤ d := signed_degree_budget _ _

theorem search_budget (want : Fin n → Bool) (d : ℕ) :
    (∃ a, ClauseSpectralSearch.witness (signed want) d = some a) ↔ n/2 ≤ d :=
  (ClauseSpectralSearch.recognizes _ d).trans (signed_degree_budget want d)

theorem sum_bad (n : ℕ) (a : Fin n → Bool) :
    (SpectralUnitLower.badCount n a : ℤ) = ∑ i, if a i then 0 else 1 := by
  induction n with
  | zero => simp [SpectralUnitLower.badCount]
  | succ n ih =>
    have h := SpectralUnitLower.count_cons n (a 0) (Fin.tail a)
    rw [Fin.cons_self_tail] at h
    rw [h, Nat.cast_add, ih, Fin.sum_univ_succ]
    cases b : a 0 <;> simp [b,Fin.tail,add_comm]

theorem affine_recognized (want : Fin n → Bool) : ClauseEnergyPolynomial.affine? (signed want) = true := by
  apply ClauseEnergyPolynomial.signed_sites (signed want) 0 data want
  intro a
  simp [violations_signed,sum_bad]

theorem model_iff (want : Fin n → Bool) (a : Fin (n+2) → Bool) :
    (signed want).eval a = true ↔ ∀ i, a (data i) = want i := by
  rw [← HotReadout.violations_zero]
  change EqualityChainCut.violations (signed want) a = 0 ↔ _
  simp [violations_signed,SpectralUnitLower.badCount,List.count_eq_zero,List.mem_ofFn]

/-- The executable affine test operates on the same public clause list as the
spectral test. Its returned data bits match every prescribed value. -/
theorem affine_found (want : Fin n → Bool) : ∃ a,
    ClauseEnergyPolynomial.solve (signed want) = .found a ∧
    (∀ i, a (data i) = want i) ∧
    IsingImprovement.weight (signed want) (EqualityChainCut.candidate (signed want) a) = -2 := by
  have aff := (ClauseEnergyPolynomial.affine_iff _).mp (affine_recognized want)
  have sat : ∃ a, (signed want).eval a=true := ⟨assignment want false false,
    (model_iff ..).mpr (by intro i; simp [assignment,data])⟩
  obtain ⟨a,found⟩ := (ClauseEnergyPolynomial.complete_on_affine _ aff).1.mpr sat
  exact ⟨a,found,(model_iff ..).mp (ClauseEnergyPolynomial.found_sound _ _ found),
    ClauseEnergyPolynomial.found_cut _ _ found⟩

end PhysicalPnp.MaskedUnitFormula
