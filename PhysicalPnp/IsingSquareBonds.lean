import PhysicalPnp.IsingGates
import PhysicalPnp.IsingParityWitness

/-! Compile a sum of squares of homogeneous integer linear spin tests to a finite
multigraph of unit signed Ising bonds, without auxiliary vertices or external fields. -/
namespace PhysicalPnp.IsingSquareBonds

open QuadraticPhase (sign)
open IsingParityWitness (signed form)
open IsingGates (Bond)
open scoped BigOperators
variable {W I : Type*} [Fintype W] [Fintype I]

/-- Cross terms of different tests are collected before bonds are emitted. -/
def coupling (c : W → I → ℤ) (i j : I) := ∑ w, c w i*c w j

omit [Fintype I] in
theorem coupling_symmetric (c : W → I → ℤ) (i j : I) : coupling c i j=coupling c j i := by
  simp [coupling,mul_comm]

def square (c : W → I → ℤ) (s : I → Bool) := ∑ w, (signed (c w) s)^2

noncomputable def candidate (c : W → I → ℤ) (M : I → I → ℝ) := ∑ w, form (c w) M

variable [DecidableEq I]

/-- Use both orderings of a distinct pair. A zero coefficient or a diagonal pair emits no bond. -/
def copies (c : W → I → ℤ) (i j : I) : ℕ := if i=j then 0 else (coupling c i j).natAbs

abbrev Edge (c : W → I → ℤ) := (i : I) × (j : I) × Fin (copies c i j)

def pair (c : W → I → ℤ) (i j : I) : Bond I :=
  ⟨.spin i false,.spin j (decide (0<coupling c i j))⟩

def bond (c : W → I → ℤ) (e : Edge c) := pair c e.1 e.2.1

omit [Fintype I] in
theorem distinct_ends (c : W → I → ℤ) (e : Edge c) : e.1≠e.2.1 := by
  rcases e with ⟨i,j,k⟩
  change i≠j
  rintro rfl
  have empty := k.isLt
  simp [copies] at empty

theorem edge_count (c : W → I → ℤ) : Fintype.card (Edge c)=∑ i, ∑ j, copies c i j := by
  simp [Edge,Fintype.card_sigma]

def energy (c : W → I → ℤ) (s : I → Bool) := ∑ e : Edge c, (bond c e).cost s

def baseline (c : W → I → ℤ) : ℤ := (∑ i, coupling c i i)-Fintype.card (Edge c)

/-- Expected cost of a unit bond as a function of the supplied spin correlation. -/
noncomputable def unitCost (q : ℤ) (m : ℝ) := if 0<q then (1+m)/2 else (1-m)/2

noncomputable def predicted (c : W → I → ℤ) (M : I → I → ℝ) :=
  ∑ e : Edge c, unitCost (coupling c e.1 e.2.1) (M e.1 e.2.1)

private theorem group_copies {R : Type*} [Semiring R] (c : W → I → ℤ) (f : I → I → R) :
    (∑ e : Edge c, f e.1 e.2.1)=∑ i,∑ j,(copies c i j:R)*f i j := by
  simp [Edge,Fintype.sum_sigma]

omit [DecidableEq I] in
private theorem regroup (c : W → I → ℤ) (M : I → I → ℝ) :
    candidate c M=∑ i,∑ j,(coupling c i j:ℝ)*M i j := by
  simp only [candidate,form,coupling,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  ring

private theorem pair_identity (q : ℤ) (m : ℝ) :
    2*(q.natAbs:ℝ)*unitCost q m=(q.natAbs:ℝ)+(q:ℝ)*m := by
  by_cases hp : 0<q
  · have absQ : (q.natAbs:ℝ)=(q:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hp.le)
    rw [unitCost,if_pos hp,absQ]
    ring
  · have absQ : (q.natAbs:ℝ)=-(q:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using
        congrArg (fun z : ℤ => (z:ℝ)) (Int.ofNat_natAbs_of_nonpos (le_of_not_gt hp))
    rw [unitCost,if_neg hp,absQ]
    ring

/-- The moment prediction and the physical cost use the identical list of unit bonds.
The two orientations of each pair permit an arbitrary real table with unit diagonal. -/
theorem moment_identity (c : W → I → ℤ) (M : I → I → ℝ) (diag : ∀i,M i i=1) :
    candidate c M=(baseline c:ℝ)+2*predicted c M := by
  have term (i j : I) : (coupling c i j:ℝ)*M i j =
      ((if i=j then (coupling c i i:ℝ) else 0)-(copies c i j:ℝ))
        +2*((copies c i j:ℝ)*unitCost (coupling c i j) (M i j)) := by
    by_cases eq : i=j
    · subst j; simp [copies,diag]
    · simpa only [if_neg eq,copies] using (show (coupling c i j:ℝ)*M i j=
        (0-((coupling c i j).natAbs:ℝ))+
        2*(((coupling c i j).natAbs:ℝ)*unitCost (coupling c i j) (M i j)) by
          linarith only [pair_identity (coupling c i j) (M i j)])
  rw [regroup,predicted,group_copies c (fun i j => unitCost (coupling c i j) (M i j)),baseline,edge_count]
  simp_rw [term]
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]

noncomputable def spinMoment (s : I → Bool) (i j : I) : ℝ := (sign (s i):ℝ)*(sign (s j):ℝ)

omit [Fintype I] [DecidableEq I] in
private theorem spin_diag (s : I → Bool) (i : I) : spinMoment s i i=1 := by
  cases h : s i <;> simp [spinMoment,sign,h]

omit [DecidableEq I] in
theorem spin_candidate (c : W → I → ℤ) (s : I → Bool) : candidate c (spinMoment s)=(square c s:ℝ) := by
  simp only [candidate,square,Int.cast_sum,Int.cast_pow]
  apply Finset.sum_congr rfl
  intro w _
  have one : IsingParityWitness.moment (fun _ : Unit => (1:ℝ)) (fun _ i => s i)=spinMoment s := by
    funext i j
    simp [IsingParityWitness.moment,spinMoment]
  simpa only [one,Fintype.sum_unique,one_mul] using
    IsingParityWitness.expectation (fun _ : Unit => (1:ℝ)) (fun _ i => s i) (c w)

theorem spin_prediction (c : W → I → ℤ) (s : I → Bool) : predicted c (spinMoment s)=(energy c s:ℝ) := by
  simp only [predicted,energy,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : 0<coupling c e.1 e.2.1 <;> cases a : s e.1 <;> cases b : s e.2.1 <;>
    norm_num [unitCost,h,spinMoment,sign,a,b,bond,pair,Bond.cost,HotChain.mismatch]

theorem spin_identity (c : W → I → ℤ) (s : I → Bool) :
    square c s=baseline c+2*(energy c s:ℤ) := by
  have h := moment_identity c (spinMoment s) (spin_diag s)
  rw [spin_candidate,spin_prediction] at h
  exact_mod_cast h

theorem gap_identity (c : W → I → ℤ) (M : I → I → ℝ) (diag : ∀i,M i i=1) (s : I → Bool) :
    2*((energy c s:ℝ)-predicted c M)=(square c s:ℝ)-candidate c M := by
  have h : (square c s:ℝ)=(baseline c:ℝ)+2*(energy c s:ℝ) := by exact_mod_cast spin_identity c s
  rw [h,moment_identity c M diag]
  ring

/-- When the table comes from normalized weights on genuine binary configurations,
the predicted energy equals the mean of the executable bond costs. -/
theorem physical_mean {S : Type*} [Fintype S] (c : W → I → ℤ) (p : S → ℝ) (obs : S → I → Bool)
    (norm : ∑ x,p x=1) :
    predicted c (IsingParityWitness.moment p obs)=∑ x,p x*(energy c (obs x):ℝ) := by
  have sums : candidate c (IsingParityWitness.moment p obs) = ∑ x,p x*(square c (obs x):ℝ) := by
    simp only [candidate,IsingParityWitness.expectation]
    rw [Finset.sum_comm]
    simp [square,Finset.mul_sum]
  have physical (x : S) : (square c (obs x):ℝ)=(baseline c:ℝ)+2*(energy c (obs x):ℝ) := by
    exact_mod_cast spin_identity c (obs x)
  simp_rw [physical,mul_add] at sums
  rw [Finset.sum_add_distrib,← Finset.sum_mul,norm,one_mul] at sums
  have scale : (∑ x,p x*(2*(energy c (obs x):ℝ)))=2*(∑ x,p x*(energy c (obs x):ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [scale,moment_identity c _ (IsingParityWitness.moment_diag p obs norm)] at sums
  linarith

/-- Unary unit-bond output length is charged even when coefficients are supplied in binary. -/
theorem edge_bound (c : W → I → ℤ) :
    Fintype.card (Edge c)≤∑ w,(∑ i,(c w i).natAbs)^2 := by
  have entry (i j : I) : copies c i j≤∑ w,(c w i).natAbs*(c w j).natAbs := by
    by_cases h : i=j
    · simp [copies,h]
    · rw [copies,if_neg h]
      have absSum := Finset.abs_sum_le_sum_abs (fun w => c w i*c w j) Finset.univ
      have bound : ((coupling c i j).natAbs:ℤ) ≤ (∑ w,(c w i*c w j).natAbs:ℕ) := by
        simpa only [Nat.cast_sum,Int.natCast_natAbs,coupling] using absSum
      simpa only [Int.natAbs_mul] using Int.ofNat_le.mp bound
  calc Fintype.card (Edge c) = ∑ i,∑ j, copies c i j := edge_count c
    _ ≤ ∑ i,∑ j,∑ w,(c w i).natAbs*(c w j).natAbs :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => entry i j
    _ = ∑ i,∑ w,∑ j,(c w i).natAbs*(c w j).natAbs :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w,(∑ i,(c w i).natAbs)^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [sq,Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- A directly enumerable list on numbered sites, with one record per actual unit interaction. -/
def records (c : W → Fin n → ℤ) : List (Bond (Fin n)) :=
  (List.ofFn fun i => (List.ofFn fun j => List.replicate (copies c i j) (pair c i j)).flatten).flatten

theorem records_length (c : W → Fin n → ℤ) : (records c).length=Fintype.card (Edge c) := by
  simp [records,List.map_ofFn,Function.comp_def,List.sum_ofFn,edge_count]

theorem records_energy (c : W → Fin n → ℤ) (s : Fin n → Bool) :
    ((records c).map (fun b => b.cost s)).sum=energy c s := by
  rw [energy,show (∑ e : Edge c,(bond c e).cost s)=∑ i,∑ j,copies c i j*(pair c i j).cost s from
    group_copies c (fun i j => (pair c i j).cost s)]
  simp [records,List.map_ofFn,Function.comp_def,List.sum_flatten,List.sum_ofFn]

/-- A finite input list of integer coefficient rows, including an empty test list. -/
def compile (tests : List (Fin n → ℤ)) : List (Bond (Fin n)) :=
  records (fun w : Fin tests.length => tests[w])

theorem compile_identity (tests : List (Fin n → ℤ)) (s : Fin n → Bool) :
    (tests.map (fun c => (signed c s)^2)).sum =
      baseline (fun w : Fin tests.length => tests[w])+
        2*Int.ofNat (((compile tests).map (fun b => b.cost s)).sum) := by
  rw [compile,records_energy]
  rw [← List.ofFn_getElem_eq_map tests (fun c => (signed c s)^2),List.sum_ofFn]
  exact spin_identity (fun w : Fin tests.length => tests[w]) s

end PhysicalPnp.IsingSquareBonds
