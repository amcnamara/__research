import PhysicalPnp.EqualityChainCutEnergy
import Mathlib.Data.Finset.Powerset

/-! Compile the full violation energy of a CNF into its integer multilinear
polynomial on Boolean inputs. The executable representation stores one record
per nonzero support. Repetition of a variable uses Boolean idempotence. -/

namespace PhysicalPnp.ClauseEnergyPolynomial

open Std.Sat
open LocalReferenceSpin (Formula)
abbrev Term (n : ℕ) := Finset (Fin n) × ℤ
abbrev Terms (n : ℕ) := List (Term n)

def bit (v : Bool) : ℤ := if v then 1 else 0
def mono (s : Finset (Fin n)) (a : Fin n→Bool) : ℤ := if ∀ i∈s, a i=true then 1 else 0

def evaluate (a : Fin n→Bool) : Terms n→ℤ
  | [] => 0
  | (s,c)::rest => c*mono s a+evaluate a rest

def coeff : Terms n → Finset (Fin n)→ℤ
  | [],_ => 0
  | (t,c)::rest,s => (if t=s then c else 0)+coeff rest s

private def timesBit (i : Fin n) (c : ℤ) (l : Terms n) : Terms n :=
  l.map (fun t=>(insert i t.1,c*t.2))

def clause : CNF.Clause (Fin n) → Terms n
  | [] => [(∅,1)]
  | (i,b)::rest =>
    let p := clause rest
    if b then p++timesBit i (-1) p else timesBit i 1 p

def raw (F : Formula n) : Terms n := F.flatMap clause

private def keys (l : Terms n) := (l.map Prod.fst).dedup
private def live (l : Terms n) := (keys l).filter (fun s => coeff l s != 0)
def collect (l : Terms n) : Terms n := (live l).map (fun s=>(s,coeff l s))
def table (F : Formula n) : Terms n := collect (raw F)

private theorem mono_insert (s : Finset (Fin n)) (i : Fin n) (a : Fin n→Bool) :
    mono (insert i s) a=bit (a i)*mono s a := by
  cases h : a i <;> simp [mono,bit,h,Finset.forall_mem_insert]

private theorem eval_append (a : Fin n→Bool) (xs ys : Terms n) :
    evaluate a (xs++ys)=evaluate a xs+evaluate a ys := by
  induction xs with
  | nil => simp [evaluate]
  | cons x l ih => simp [evaluate,ih,add_assoc]

private theorem eval_times (i : Fin n) (c : ℤ) (ts : Terms n) (a : Fin n→Bool) :
    evaluate a (timesBit i c ts)=c*bit (a i)*evaluate a ts := by
  induction ts with
  | nil => simp [timesBit,evaluate]
  | cons t ts ih =>
    change c*t.2*mono (insert i t.1) a+evaluate a (timesBit i c ts) =
      c*bit (a i)*(t.2*mono t.1 a+evaluate a ts)
    rw [mono_insert,ih]; ring

theorem clause_exact (l : CNF.Clause (Fin n)) (a : Fin n→Bool) :
    evaluate a (clause l)=if l.eval a then 0 else 1 := by
  induction l with
  | nil => simp [clause,evaluate,mono,CNF.Clause.eval]
  | cons l rest ih =>
    obtain ⟨i,b⟩ := l
    have step : CNF.Clause.eval a ((i,b)::rest) = ((a i==b) || CNF.Clause.eval a rest) := rfl
    rw [step]
    cases b <;> cases ai : a i <;> cases r : CNF.Clause.eval a rest <;>
      simp [clause,eval_append,eval_times,ih,ai,r,bit]

theorem raw_exact (F : Formula n) (a : Fin n→Bool) :
    evaluate a (raw F)=(EqualityChainCut.violations F a:ℤ) := by
  induction F with
  | nil => simp [raw,evaluate,EqualityChainCut.violations]
  | cons c l ih =>
    change evaluate a (clause c++raw l)=_
    rw [eval_append,clause_exact,ih]
    cases h : c.eval a <;> simp [EqualityChainCut.violations,h,add_comm]

private theorem coeff_absent (ts : Terms n) (s : Finset (Fin n)) (h : s∉ts.map Prod.fst) :
    coeff ts s=0 := by
  induction ts with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [coeff,Ne.symm h.1,ih h.2]

private theorem coeff_distinct (f : Finset (Fin n)→ℤ) (ks : List (Finset (Fin n)))
    (distinct : ks.Nodup) (s : Finset (Fin n)) :
    coeff (ks.map (fun t=>(t,f t))) s=if s∈ks then f s else 0 := by
  induction ks with
  | nil => simp [coeff]
  | cons k ks ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp distinct
    by_cases eq : k=s
    · subst k; simp [coeff,ih nodup,fresh]
    · simp [coeff,ih nodup,eq,Ne.symm eq]

theorem collect_coeff (l : Terms n) (s : Finset (Fin n)) : coeff (collect l) s=coeff l s := by
  have nd : (live l).Nodup := (List.nodup_dedup _).filter _
  rw [collect,coeff_distinct _ _ nd]
  by_cases zero : coeff l s=0
  · simp [zero]
  · have mem : s∈l.map Prod.fst := by
      by_contra missing
      exact zero (coeff_absent l s missing)
    simp [live,keys,mem,zero]

theorem distinct_supports (F : Formula n) : ((table F).map Prod.fst).Nodup := by
  have nd : (live (raw F)).Nodup := (List.nodup_dedup _).filter _
  simpa [table,collect,List.map_map,Function.comp_def] using nd

theorem nonzero_coeff (F : Formula n) (s : Finset (Fin n)) (c : ℤ) :
    (s,c)∈table F ↔ coeff (raw F) s=c ∧ c≠0 := by
  constructor
  · intro mem
    obtain ⟨t,m,eq⟩ := List.mem_map.mp mem
    obtain rfl : t=s := congrArg Prod.fst eq
    have zz : coeff (raw F) t=c := congrArg Prod.snd eq
    have h : (coeff (raw F) t != 0)=true := (List.mem_filter.mp m).2
    exact ⟨zz,by simpa [← zz] using h⟩
  · rintro ⟨rfl,h⟩
    have mem : s∈(raw F).map Prod.fst := by
      by_contra missing
      exact h (coeff_absent _ _ missing)
    exact List.mem_map.mpr ⟨s,by simp [live,keys,mem,h],rfl⟩

private def indicator (s : Finset (Fin n)) (i : Fin n) : Bool := decide (i∈s)

private theorem indicator_mono (s t : Finset (Fin n)) : mono t (indicator s)=if t⊆s then 1 else 0 := by
  simp [mono,indicator,Finset.subset_iff]

/-- On the assignment with precisely S true the energy is the sum of all
coefficients supported inside S. This identity is used only in the proof. -/
private theorem eval_indicator (ts : Terms n) (s : Finset (Fin n)) :
    evaluate (indicator s) ts=∑ t∈s.powerset,coeff ts t := by
  induction ts with
  | nil => simp [evaluate,coeff]
  | cons t ts ih =>
    rcases t with ⟨u,c⟩
    simp only [evaluate,coeff,indicator_mono,ih,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq]
    by_cases sub : u⊆s <;> simp [sub]

private theorem from_coeff (xs ys : Terms n) (same : ∀ s,coeff xs s=coeff ys s) (a : Fin n→Bool) :
    evaluate a xs=evaluate a ys := by
  let s := Finset.univ.filter (fun i : Fin n => a i)
  have eq : indicator s=a := by funext i; simp [indicator,s]
  rw [←eq,eval_indicator,eval_indicator]
  exact Finset.sum_congr rfl fun t _=>same t

theorem table_exact (F : Formula n) (a : Fin n→Bool) :
    evaluate a (table F)=(EqualityChainCut.violations F a:ℤ) :=
  (from_coeff _ _ (collect_coeff (raw F)) a).trans (raw_exact F a)

/-- Multilinear integer coefficients on the Boolean cube are unique. -/
theorem coefficients_unique (p q : Terms n) (equal : ∀ a,evaluate a p=evaluate a q) (s : Finset (Fin n)) :
    coeff p s=coeff q s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have sums := equal (indicator s)
    rw [eval_indicator,eval_indicator] at sums
    have contains : s∈s.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
    have rest : (∑ t∈s.powerset.erase s,coeff p t)=∑ t∈s.powerset.erase s,coeff q t := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp mem,ne⟩)
    rw [← Finset.sum_erase_add _ _ contains,← Finset.sum_erase_add s.powerset (coeff q) contains,rest] at sums
    exact add_left_cancel sums

private def linearTerms (c : ℤ) (w : Fin n→ℤ) : Terms n :=
  (∅,c)::(List.finRange n).map (fun i=>({i},w i))

private theorem linear_eval (c : ℤ) (w : Fin n→ℤ) (a : Fin n→Bool) :
    evaluate a (linearTerms c w)=c+∑ i,w i*bit (a i) := by
  have el (xs : List (Fin n)) :
      evaluate a (xs.map (fun i=>({i},w i)))=(xs.map (fun i=>w i*bit (a i))).sum := by
    induction xs with
    | nil => rfl
    | cons i l ih => simp [evaluate,mono,bit,ih]
  rw [linearTerms,evaluate,el,←List.ofFn_eq_map,List.sum_ofFn]
  simp [mono]

private theorem linear_coeff (c : ℤ) (w : Fin n→ℤ) (s : Finset (Fin n)) :
    coeff (linearTerms c w) s = (if ∅=s then c else 0) + ∑ i,if {i}=s then w i else 0 := by
  have el (xs : List (Fin n)) :
      coeff (xs.map (fun i=>({i},w i))) s=(xs.map (fun i=>if {i}=s then w i else 0)).sum := by
    induction xs with
    | nil => rfl
    | cons i l ih => simp [coeff,ih]
  rw [linearTerms,coeff,el,←List.ofFn_eq_map,List.sum_ofFn]

private theorem linear_empty (c : ℤ) (w : Fin n→ℤ) : coeff (linearTerms c w) ∅=c := by
  simp [linear_coeff]

private theorem linear_single (c : ℤ) (w : Fin n→ℤ) (i : Fin n) :
    coeff (linearTerms c w) {i}=w i := by
  have ne : (∅ : Finset (Fin n))≠{i} := by
    intro eq
    have hold : i∈(∅ : Finset (Fin n)) := eq ▸ Finset.mem_singleton_self i
    simp at hold
  simp [linear_coeff,ne]

private theorem linear_large (c : ℤ) (w : Fin n→ℤ) (s : Finset (Fin n)) (large : 2≤s.card) :
    coeff (linearTerms c w) s=0 := by
  have nonempty : ∅ ≠ s := by rintro rfl; simp at large
  have notOne (i : Fin n) : {i}≠s := by rintro rfl; simp at large
  simp [linear_coeff,nonempty,notOne]

def small (t : Terms n) : Bool := t.all (fun p=>decide (p.1.card≤1))
def affine? (F : Formula n) := small (table F)

def IsAffine (F : Formula n) : Prop :=
  ∃ (c : ℤ) (w : Fin n→ℤ), ∀ a, (EqualityChainCut.violations F a:ℤ)=c+∑ i,w i*bit (a i)

private theorem test_coeff (F : Formula n) :
    affine? F=true ↔ ∀ s : Finset (Fin n), 2≤s.card → coeff (table F) s=0 := by
  constructor
  · intro yes s big
    have allSmall := List.all_eq_true.mp yes
    rw [table,collect_coeff]
    by_contra nz
    have mem := (nonzero_coeff F s _).mpr ⟨rfl,nz⟩
    have little : s.card≤1 := of_decide_eq_true (allSmall _ mem)
    omega
  · intro high
    apply List.all_eq_true.mpr
    rintro ⟨s,z⟩ mem
    apply decide_eq_true
    by_contra! big
    obtain ⟨val,nz⟩ := (nonzero_coeff F s z).mp mem
    have off := high s big
    rw [table,collect_coeff,val] at off
    exact nz off

def constant (F : Formula n) := coeff (table F) ∅
def unary (F : Formula n) (i : Fin n) := coeff (table F) {i}

/-- The canonical affine expression retains the empty support, even on
an unsatisfiable constant penalty such as the empty clause. -/
theorem affine_value (F : Formula n) (h : affine? F=true) (a : Fin n→Bool) :
    (EqualityChainCut.violations F a:ℤ)=constant F+∑ i,unary F i*bit (a i) := by
  have same (s : Finset (Fin n)) : coeff (table F) s=coeff (linearTerms (constant F) (unary F)) s := by
    by_cases zero : s.card=0
    · obtain rfl := Finset.card_eq_zero.mp zero; exact (linear_empty ..).symm
    by_cases one : s.card=1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one; exact (linear_single (constant F) (unary F) i).symm
    have high : 2≤s.card := by omega
    rw [(test_coeff F).mp h s high,linear_large _ _ _ high]
  rw [←table_exact,←linear_eval]
  exact from_coeff _ _ same a

theorem affine_iff (F : Formula n) : affine? F=true ↔ IsAffine F := by
  refine ⟨fun h=>⟨constant F,unary F,affine_value F h⟩,?_⟩
  rintro ⟨c,w,h⟩
  apply (test_coeff F).mpr
  intro s high
  have same (a : Fin n→Bool) : evaluate a (table F)=evaluate a (linearTerms c w) := by
    rw [table_exact,h,linear_eval]
  rw [coefficients_unique _ _ same s,linear_large _ _ _ high]

def choose (t : Terms n) (i : Fin n) := decide (coeff t {i}<0)
def choice (F : Formula n) := choose (table F)

private theorem choose_term (z : ℤ) (v : Bool) : z*bit (decide (z<0)) ≤ z*bit v := by
  by_cases negative : z<0 <;> cases v <;> simp [bit,negative] <;> omega

theorem choice_min (F : Formula n) (aff : affine? F=true) (a : Fin n→Bool) :
    EqualityChainCut.violations F (choice F) ≤ EqualityChainCut.violations F a := by
  apply Int.ofNat_le.mp
  rw [affine_value F aff,affine_value F aff]
  exact add_le_add_left (Finset.sum_le_sum (fun i _=>choose_term (unary F i) (a i))) _

inductive Answer (n : ℕ) where
  | found (assignment : Fin n→Bool)
  | unsat
  | unknown
  deriving DecidableEq

/-- The original CNF always checks a proposed model. An unsatisfiability
result also requires the collected polynomial to be affine. -/
def solve (F : Formula n) : Answer n :=
  let t := table F
  let a := choose t
  if F.eval a then .found a else if small t then .unsat else .unknown

theorem solve_of_choice (F : Formula n) (good : F.eval (choice F)=true) :
    solve F=.found (choice F) := by
  change (if F.eval (choice F) then Answer.found (choice F)
    else if affine? F then Answer.unsat else Answer.unknown) = _
  rw [if_pos good]

theorem found_sound (F : Formula n) (a : Fin n→Bool) (h : solve F=.found a) : F.eval a=true := by
  change (if F.eval (choice F) then _ else if affine? F then _ else _) = _ at h
  cases ok : F.eval (choice F) <;> cases af : affine? F <;> simp [ok,af] at h <;> exact h ▸ ok

private theorem zero_iff (F : Formula n) (a : Fin n→Bool) : EqualityChainCut.violations F a=0 ↔ F.eval a=true := by
  simp [EqualityChainCut.violations,Std.Sat.CNF.eval,List.filter_eq_nil_iff,List.all_eq_true]

theorem unsat_sound (F : Formula n) (h : solve F=.unsat) : ¬∃ a,F.eval a=true := by
  rintro ⟨a,ok⟩
  have candidate : F.eval (choice F)=false ∧ affine? F=true := by
    change (if F.eval (choice F) then _ else if affine? F then _ else _) = _ at h
    cases test : F.eval (choice F) <;> cases af : affine? F <;> simp_all
  have best := choice_min F candidate.2 a
  rw [(zero_iff F a).mpr ok] at best
  exact Bool.noConfusion (((zero_iff F _).mp (Nat.eq_zero_of_le_zero best)).symm.trans candidate.1)

theorem complete_on_affine (F : Formula n) (aff : IsAffine F) :
    ((∃ a,solve F=.found a) ↔ ∃ a,F.eval a=true) ∧ (solve F=.unsat ↔ ¬∃ a,F.eval a=true) := by
  have test := (affine_iff F).mpr aff
  by_cases good : F.eval (choice F)=true
  · have yes := solve_of_choice F good
    simp [yes,show ∃a,F.eval a=true from ⟨_,good⟩]
  · have no : solve F=.unsat := by
      change (if F.eval (choice F) then _ else if affine? F then _ else _)=_
      simp [good,test]
    simp [no,unsat_sound F no]

theorem found_cut (F : Formula n) (a : Fin n→Bool) (h : solve F=.found a) :
    IsingImprovement.weight F (EqualityChainCut.candidate F a) = -2 := by
  rw [EqualityChainCut.candidate_weight,(zero_iff F a).mpr (found_sound F a h)]; decide

/-- A sum of signed single-bit mismatch penalties is recognized even when
its original clauses have higher arity or several penalties share a site. -/
theorem signed_sites (F : Formula n) (base : ℤ) (site : Fin m→Fin n) (want : Fin m→Bool)
    (h : ∀ a, (EqualityChainCut.violations F a:ℤ)=
      base+∑ j, if a (site j)=want j then (0:ℤ) else 1) : affine? F=true := by
  let slope (j : Fin m) : ℤ := if want j then -1 else 1
  let w (i : Fin n) := ∑ j, if site j=i then slope j else 0
  apply (affine_iff F).mpr
  refine ⟨base+∑ j,bit (want j),w,?_⟩
  intro a
  have regroup : (∑ i, w i*bit (a i)) = ∑ j,slope j*bit (a (site j)) := by
    change (∑ i, (∑ j,if site j=i then slope j else 0)*bit (a i))=_
    simp_rw [Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  have term (j : Fin m) : (if a (site j)=want j then (0:ℤ) else 1)=
      bit (want j)+slope j*bit (a (site j)) := by
    cases h₁ : want j <;> cases h₂ : a (site j) <;> simp [bit,slope,h₁,h₂]
  rw [h,regroup]
  simp_rw [term,Finset.sum_add_distrib,add_assoc]

/-- Neither input clause is unary, but together they cost exactly one
when the first bit is false. -/
def cancelling : Formula 2 := [[(0,true),(1,true)],[(0,true),(1,false)]]

theorem cancellation_control : affine? cancelling=true ∧
    constant cancelling=1 ∧ unary cancelling 0 = -1 ∧ unary cancelling 1=0 ∧
    solve cancelling=.found (fun i=>i==0) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  have good : cancelling.eval (choice cancelling)=true := by decide
  rw [solve_of_choice cancelling good]
  apply congrArg Answer.found
  funext i
  fin_cases i <;> decide

/-- Both a repeated literal and an opposite-sign tautology occur; the
empty clause leaves an unavoidable constant penalty. -/
def repeated : Formula 1 := [[],[(0,true),(0,true)],[(0,true),(0,false)]]

theorem repeated_control : affine? repeated=true ∧ constant repeated=2 ∧
    unary repeated 0 = -1 ∧ solve repeated=.unsat := by decide

end PhysicalPnp.ClauseEnergyPolynomial
