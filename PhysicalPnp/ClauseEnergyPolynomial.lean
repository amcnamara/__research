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

end PhysicalPnp.ClauseEnergyPolynomial
