import PhysicalPnp.MaskedUnitFormula
import PhysicalPnp.ClauseQuadratic

/-! Apply a reversible Toffoli change of variables to a signed unit formula.
Its full violation histogram survives. The public collected polynomial has a
nonzero cubic term, and reversing the single gate recovers the unique model. -/
namespace PhysicalPnp.ClauseReversibleControl

open LocalReferenceSpin (Formula)
open Std.Sat
open scoped Polynomial

def first (n : ℕ) : Fin (n+3) := ⟨0,by omega⟩
def second (n : ℕ) : Fin (n+3) := ⟨1,by omega⟩
def target (n : ℕ) : Fin (n+3) := ⟨2,by omega⟩
abbrev Bits (n : ℕ) := Fin (n+3) → Bool

def toffoli (x : Bits n) : Bits n := fun i =>
  if i=target n then xor (x i) (x (first n) && x (second n)) else x i

private theorem xor_twice (b c : Bool) : xor (xor b c) c = b := by cases b <;> cases c <;> rfl

theorem involutive (x : Bits n) : toffoli (toffoli x) = x := by
  funext i
  by_cases h : i=target n
  · subst i
    simp [toffoli,first,second,target,Fin.ext_iff,xor_twice]
  · simp [toffoli,h]

def toffoliEquiv (n : ℕ) : Bits n ≃ Bits n := ⟨toffoli,toffoli,involutive,involutive⟩

def forbidden (n : ℕ) (w b d : Bool) : CNF.Clause (Fin (n+3)) :=
  [(first n,!b),(second n,!d),(target n,xor w (b && d))]

/-- Each control assignment has one forbidden target value. -/
def gate (n : ℕ) (w : Bool) : Formula (n+3) :=
  [forbidden n w false false,forbidden n w false true,forbidden n w true false,forbidden n w true true]

def row (want : Bits n) (i : Fin (n+3)) : Formula (n+3) :=
  if i=target n then gate n (want i) else [[(i,want i)]]

def formula (want : Bits n) : Formula (n+3) := (List.finRange (n+3)).flatMap (row want)

private theorem sum_rows {R : Type*} [AddCommMonoid R] (want : Bits n) (f : Formula (n+3) → R)
    (zero : f []=0) (app : ∀ A B, f (A++B)=f A+f B) : f (formula want) = ∑ i, f (row want i) := by
  have tally (is : List (Fin (n+3))) : f (is.flatMap (row want)) =
      (is.map (fun i=>f (row want i))).sum := by
    induction is with
    | nil => exact zero
    | cons i is ih => simp [app,ih]
  rw [formula,tally,← List.ofFn_eq_map,List.sum_ofFn]

theorem clause_count (want : Bits n) : (formula want).length=n+6 := by
  rw [sum_rows want List.length rfl (fun _ _ => List.length_append)]
  have size (i : Fin (n+3)) : (row want i).length = 1+(if i=target n then 3 else 0) := by
    by_cases h : i=target n <;> simp [row,gate,h]
  simp only [size,Finset.sum_add_distrib]
  simp

theorem gate_violations (w : Bool) (a : Bits n) :
    EqualityChainCut.violations (gate n w) a = if toffoli a (target n) == w then 0 else 1 := by
  cases h : a (first n) <;> cases j : a (second n) <;> cases k : a (target n) <;> cases w <;>
    simp [EqualityChainCut.violations,gate,forbidden,CNF.Clause.eval,toffoli,h,j,k]

private theorem row_violations (want a : Bits n) (i : Fin (n+3)) :
    EqualityChainCut.violations (row want i) a = if toffoli a i == want i then 0 else 1 := by
  by_cases h : i=target n
  · subst i; simp [row,gate_violations]
  · cases bit : a i <;> cases w : want i <;>
      simp [row,h,toffoli,EqualityChainCut.violations,CNF.Clause.eval,bit,w]

theorem violations (want a : Bits n) : EqualityChainCut.violations (formula want) a =
    SpectralUnitLower.badCount (n+3) (fun i => toffoli a i == want i) := by
  apply Int.ofNat_inj.mp
  rw [MaskedUnitFormula.sum_bad]
  rw [sum_rows want (fun F => (EqualityChainCut.violations F a : ℤ)) rfl
    (by intros; simp [EqualityChainCut.violations])]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_violations]
  split <;> rfl

private theorem bad_zero (a b : Fin m → Bool) :
    SpectralUnitLower.badCount m (fun i=>a i == b i)=0 ↔ a=b := by
  simp [SpectralUnitLower.badCount,List.count_eq_zero,List.mem_ofFn,funext_iff]

theorem model_iff (want a : Bits n) : (formula want).eval a=true ↔ a=toffoli want := by
  rw [← HotReadout.violations_zero]
  change EqualityChainCut.violations (formula want) a=0 ↔ _
  rw [violations,bad_zero]
  exact ⟨fun e => (involutive a).symm.trans (congrArg toffoli e),
    fun e => (congrArg toffoli e).trans (involutive want)⟩

private theorem mem_formula (want : Bits n) (c : CNF.Clause (Fin (n+3))) :
    c ∈ formula want ↔ c ∈ gate n (want (target n)) ∨ ∃ i, i ≠ target n ∧ c=[(i,want i)] := by
  simp only [formula,List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i=target n
    · subst i; exact .inl (by simpa [row] using hi)
    · exact .inr ⟨i,h,by simpa [row,h] using hi⟩
  · rintro (h|⟨i,hi,h⟩)
    · exact ⟨target n,by simpa [row] using h⟩
    · exact ⟨i,by simpa [row,hi] using h⟩

/-- Recover all programmed signs from the clause records using the public gate
wiring. The row for two false controls identifies the target sign. -/
def programmed (F : Formula (n+3)) (i : Fin (n+3)) : Bool :=
  decide ((if i=target n then forbidden n true false false else [(i,true)]) ∈ F)

theorem programmed_formula (want : Bits n) : programmed (formula want)=want := by
  funext i
  by_cases h : i=target n
  · subst i
    cases bit : want (target n) <;> simp [programmed,mem_formula,gate,forbidden,bit]
  · have yes : [(i,true)] ∈ formula want ↔ want i=true := by
      rw [mem_formula]
      constructor
      · rintro (bad|⟨j,_,eq⟩)
        · simp [gate,forbidden] at bad
        · have vars : i=j := congrArg (fun c : CNF.Clause (Fin (n+3)) => (c.headD (i,true)).1) eq
          subst j
          exact (congrArg (fun c : CNF.Clause (Fin (n+3)) => (c.headD (i,true)).2) eq).symm
      · intro bit
        exact .inr ⟨i,h,by simp [bit]⟩
    simp [programmed,h,yes]

def recover (F : Formula (n+3)) : Bits n := toffoli (programmed F)

theorem recovery (want : Bits n) : recover (formula want)=toffoli want ∧
    (formula want).eval (recover (formula want))=true := by simp [recover,programmed_formula,model_iff]

theorem sum_observable {R : Type*} [AddCommMonoid R] (want : Bits n) (f : ℕ→R) :
    (∑ a : Bits n, f (EqualityChainCut.violations (formula want) a)) =
      ∑ a : Bits n, f (EqualityChainCut.violations (SpectralUnitLower.units (n+3)) a) := by
  simp only [violations,SpectralUnitLower.violations_units]
  exact ((toffoliEquiv n).sum_comp (fun a => f (SpectralUnitLower.badCount (n+3) (fun i=>a i == want i)))).trans
    (MaskedUnitFormula.sum_mismatches want f)

theorem score_eq (want : Bits n) (p : ℚ[X]) :
    ClauseSpectralSearch.polynomialScore (formula want) p = SpectralUnitLower.trace (n+3) p :=
  sum_observable want (fun u => (1-(u:ℚ))*(p.eval (u:ℚ))^2)

theorem search_budget (want : Bits n) (d : ℕ) :
    (∃ a, ClauseSpectralSearch.witness (formula want) d = some a) ↔ (n+3)/2 ≤ d := by
  rw [ClauseSpectralSearch.recognizes]
  simp only [score_eq]
  exact SpectralUnitUpper.degree_budget _ _

theorem search_output (want : Bits n) (d : ℕ) : ClauseSpectralSearch.witness (formula want) d =
    if (n+3)/2≤d then some (toffoli want) else none := by
  by_cases high : (n+3)/2≤d
  · obtain ⟨a,hit⟩ := (search_budget want d).mpr high
    have eq := (model_iff want a).mp (ClauseSpectralSearch.sound _ _ _ hit)
    simpa only [if_pos high,eq] using hit
  · rw [if_neg high]
    cases h : ClauseSpectralSearch.witness (formula want) d with
    | none => rfl
    | some a => exact (high ((search_budget ..).mp ⟨a,h⟩)).elim

theorem cut_weight (want : Bits n) : IsingImprovement.weight (formula want)
    (EqualityChainCut.candidate (formula want) (toffoli want)) = -2 := by
  rw [EqualityChainCut.candidate_weight,
    (EqualityChainCut.zero_violations ..).mpr ((model_iff ..).mpr rfl)]
  decide

open ClauseEnergyPolynomial (Terms coeff raw table)

def triple (n : ℕ) : Finset (Fin (n+3)) := {first n,second n,target n}

theorem triple_card (n : ℕ) : (triple n).card=3 := rfl

def cubic (w : Bool) : ℤ := if w then 2 else -2

private theorem gate_coeff (n : ℕ) (w : Bool) : coeff (raw (gate n w)) (triple n)=cubic w := by
  cases w <;> rfl

private theorem unit_coeff (i : Fin (n+3)) (w : Bool) : coeff (raw [[(i,w)]]) (triple n)=0 := by
  have single : ({i} : Finset (Fin (n+3))) ≠ triple n := by
    intro eq
    have h := congrArg Finset.card eq
    simp [triple_card] at h
  have empty : (∅ : Finset (Fin (n+3))) ≠ triple n := by
    intro eq
    have h := congrArg Finset.card eq
    simp [triple_card] at h
  cases w
  · change (if insert i ∅ = triple n then (1:ℤ) else 0)+0=0
    simp [single]
  · change (if ∅ = triple n then (1:ℤ) else 0)+
      ((if insert i ∅ = triple n then (-1:ℤ) else 0)+0)=0
    simp [single,empty]

private theorem coeff_append (p q : Terms m) (s : Finset (Fin m)) :
    coeff (p++q) s = coeff p s+coeff q s := by induction p <;> simp [coeff, *,add_assoc]

theorem cubic_coeff (want : Bits n) : coeff (table (formula want)) (triple n)=cubic (want (target n)) := by
  rw [ClauseEnergyPolynomial.table,ClauseEnergyPolynomial.collect_coeff]
  rw [sum_rows want (fun F=>coeff (raw F) (triple n)) rfl (by simp [raw,coeff_append])]
  have each (i : Fin (n+3)) : coeff (raw (row want i)) (triple n) =
      if i=target n then cubic (want i) else 0 := by
    by_cases h : i=target n <;> simp [row,h,gate_coeff,unit_coeff]
  simp [each]

theorem cubic_record (want : Bits n) : (triple n,cubic (want (target n))) ∈ table (formula want) := by
  apply (ClauseEnergyPolynomial.nonzero_coeff ..).mpr
  refine ⟨?_,by cases want (target n) <;> decide⟩
  simpa only [ClauseEnergyPolynomial.table,ClauseEnergyPolynomial.collect_coeff] using cubic_coeff want

open private coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

/-- Every integer multilinear representation on these exposed spins needs
a support of size at least three, even if quadratic coefficients are unrestricted. -/
theorem no_quadratic (want : Bits n) : ¬∃ p : Terms (n+3),
    (∀ t ∈ p, t.1.card≤2) ∧ ∀ a, ClauseEnergyPolynomial.evaluate a p =
      (EqualityChainCut.violations (formula want) a : ℤ) := by
  rintro ⟨p,small,same⟩
  have missing : triple n ∉ p.map Prod.fst := by
    intro seen
    obtain ⟨t,ht,hs⟩ := List.mem_map.mp seen
    have bound := small t ht
    rw [hs,triple_card] at bound
    omega
  have eq := ClauseEnergyPolynomial.coefficients_unique p (table (formula want))
    (fun a => (same a).trans (ClauseEnergyPolynomial.table_exact _ _).symm) (triple n)
  rw [coeff_absent p _ missing,cubic_coeff] at eq
  cases bit : want (target n) <;> simp [cubic,bit] at eq

theorem outside (want : Bits n) :
    ClauseEnergyPolynomial.affine? (formula want)=false ∧ ClauseQuadratic.recognize (formula want)=false := by
  constructor
  · cases h : ClauseEnergyPolynomial.affine? (formula want) with
    | false => rfl
    | true =>
      have all : (table (formula want)).all (fun t=>decide (t.1.card≤1))=true := h
      have small : (triple n).card ≤ 1 := of_decide_eq_true (List.all_eq_true.mp all _ (cubic_record want))
      rw [triple_card] at small
      omega
  · cases h : ClauseQuadratic.recognize (formula want) with
    | false => rfl
    | true =>
      have all : (table (formula want)).all (fun t=>decide (ClauseQuadratic.good t))=true := h
      have bad : ClauseQuadratic.good (triple n,cubic (want (target n))) :=
        of_decide_eq_true (List.all_eq_true.mp all _ (cubic_record want))
      have small := bad.1
      change (triple n).card ≤ 2 at small
      rw [triple_card] at small
      omega

end PhysicalPnp.ClauseReversibleControl
