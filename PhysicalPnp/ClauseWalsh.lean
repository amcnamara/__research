import PhysicalPnp.ClauseWalshCharacters
import PhysicalPnp.ClauseEnergyPolynomial

/-! Sparse integer Walsh expansion of the number of violated public clauses.
A k-literal failure indicator expands after multiplying by 2^k. Lifting all
clauses to the power of two for the widest clause gives a common scale. -/

namespace PhysicalPnp.ClauseWalsh

open Std.Sat
open LocalReferenceSpin (Formula)
open CubicEncoding (sign)
open private keys live coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

abbrev Term := ClauseEnergyPolynomial.Term
abbrev Terms := ClauseEnergyPolynomial.Terms
abbrev coeff (ts : Terms n) (s : Finset (Fin n)) := ClauseEnergyPolynomial.coeff ts s

def evaluate (x : Fin n→Bool) (ts : Terms n) : ℤ :=
  (ts.map (fun t=>t.2*character t.1 x)).sum

def width : Formula n→ℕ
  | [] => 0
  | c::F => max c.length (width F)

def scale (F : Formula n) : ℤ := 2^(width F)

theorem scale_pos (F : Formula n) : 0<scale F := by unfold scale; positivity

theorem width_spec (F : Formula n) (c : CNF.Clause (Fin n)) (mem : c∈F) : c.length≤width F := by
  induction F with
  | nil => contradiction
  | cons d F ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact Nat.le_max_left ..
    · exact (ih h).trans (Nat.le_max_right ..)

theorem width_le (F : Formula n) (W : ℕ) (h : ∀ c∈F,c.length≤W) : width F≤W := by
  induction F with
  | nil => exact Nat.zero_le _
  | cons c F ih =>
    exact max_le (h c List.mem_cons_self) (ih (fun d mem=>h d (List.mem_cons_of_mem _ mem)))

def polarity (b : Bool) : ℤ := if b then 1 else -1

def shifted (i : Fin n) (r : ℤ) (ts : Terms n) :=
  ts.map (fun t=>(toggle i t.1,r*t.2))

def clause : CNF.Clause (Fin n)→Terms n
  | [] => [(∅,1)]
  | (i,b)::rest =>
    let q := clause rest
    q++shifted i (polarity b) q

def liftScale (v : ℤ) (ts : Terms n) : Terms n := ts.map (fun t=>(t.1,v*t.2))

def rawAt (W : ℕ) (F : Formula n) : Terms n :=
  F.flatMap (fun c=>liftScale (2^(W-c.length)) (clause c))

def raw (F : Formula n) := rawAt (width F) F
def table (F : Formula n) := ClauseEnergyPolynomial.collect (raw F)

@[simp] theorem evaluate_nil (x : Fin n→Bool) : evaluate x []=0 := rfl
@[simp] theorem evaluate_cons (x : Fin n→Bool) (t : Term n) (ts : Terms n) :
    evaluate x (t::ts)=t.2*character t.1 x+evaluate x ts := rfl

theorem evaluate_append (x : Fin n→Bool) (ts us : Terms n) :
    evaluate x (ts++us)=evaluate x ts+evaluate x us := by simp [evaluate]

private theorem shifted_value (x : Fin n→Bool) (i : Fin n) (r : ℤ) (ts : Terms n) :
    evaluate x (shifted i r ts)=r*sign (x i)*evaluate x ts := by
  induction ts with
  | nil => simp [shifted]
  | cons p ts ih =>
    change (r*p.2)*character (toggle i p.1) x+evaluate x (shifted i r ts)=_
    rw [character_toggle,ih,evaluate_cons]
    ring

theorem clause_exact (c : CNF.Clause (Fin n)) (x : Fin n→Bool) :
    evaluate x (clause c)=2^c.length*(if c.eval x then 0 else 1) := by
  induction c with
  | nil => simp [clause]
  | cons p c ih =>
    rcases p with ⟨i,b⟩
    rw [clause,evaluate_append,shifted_value,ih]
    cases a : x i <;> cases b <;> cases h : CNF.Clause.eval x c <;>
      simp [a,h,polarity,sign,pow_succ,mul_two]

private theorem lift_value (x : Fin n→Bool) (v : ℤ) (ts : Terms n) :
    evaluate x (liftScale v ts)=v*evaluate x ts := by
  induction ts with
  | nil => simp [liftScale]
  | cons p ts ih =>
    change (v*p.2)*character p.1 x+evaluate x (liftScale v ts)=_
    rw [ih,evaluate_cons]
    ring

theorem rawAt_exact (W : ℕ) (F : Formula n) (h : ∀ c∈F,c.length≤W) (x : Fin n→Bool) :
    evaluate x (rawAt W F)=(2:ℤ)^W*(EqualityChainCut.violations F x:ℤ) := by
  induction F with
  | nil => simp [rawAt,EqualityChainCut.violations]
  | cons c F ih =>
    change evaluate x (liftScale (2^(W-c.length)) (clause c)++rawAt W F)=_
    rw [evaluate_append,lift_value,clause_exact,←mul_assoc,←pow_add,Nat.sub_add_cancel (h c List.mem_cons_self),
      ih (fun d mem=>h d (List.mem_cons_of_mem _ mem))]
    cases ok : c.eval x <;> simp [EqualityChainCut.violations,ok,mul_add,add_comm]

private theorem by_support (ts : Terms n) (x : Fin n→Bool) :
    evaluate x ts=∑ s : Finset (Fin n),ClauseEnergyPolynomial.coeff ts s*character s x := by
  induction ts with
  | nil => simp [ClauseEnergyPolynomial.coeff]
  | cons t ts ih =>
    simp only [evaluate_cons,ClauseEnergyPolynomial.coeff,add_mul,Finset.sum_add_distrib,ih,ite_mul,zero_mul]
    rw [Finset.sum_ite_eq]
    simp

theorem table_exact (F : Formula n) (x : Fin n→Bool) :
    evaluate x (table F)=scale F*(EqualityChainCut.violations F x:ℤ) := by
  rw [by_support,table]
  simp_rw [ClauseEnergyPolynomial.collect_coeff]
  exact (by_support _ x).symm.trans (rawAt_exact (width F) F (width_spec F) x)

theorem distinct_supports (F : Formula n) : ((table F).map Prod.fst).Nodup := by
  have nd : (live (raw F)).Nodup := (List.nodup_dedup _).filter _
  simpa [table,ClauseEnergyPolynomial.collect,List.map_map,Function.comp_def] using nd

theorem table_mem (F : Formula n) (s : Finset (Fin n)) (c : ℤ) :
    (s,c)∈table F ↔ ClauseEnergyPolynomial.coeff (raw F) s=c ∧ c≠0 := by
  constructor
  · intro mem
    obtain ⟨t,m,eq⟩ := List.mem_map.mp mem
    obtain rfl : t=s := congrArg Prod.fst eq
    have val : ClauseEnergyPolynomial.coeff (raw F) t=c := congrArg Prod.snd eq
    have nz : (ClauseEnergyPolynomial.coeff (raw F) t != 0)=true := (List.mem_filter.mp m).2
    exact ⟨val,by simpa [←val] using nz⟩
  · rintro ⟨rfl,h⟩
    have mem : s∈(raw F).map Prod.fst := by
      by_contra missing
      exact h (coeff_absent _ _ missing)
    exact List.mem_map.mpr ⟨s,by simp [live,keys,mem,h],rfl⟩

theorem coefficient_formula (ts : Terms n) (s : Finset (Fin n)) :
    (∑ x : Fin n→Bool,evaluate x ts*character s x)=ClauseEnergyPolynomial.coeff ts s*(2:ℤ)^n := by
  induction ts with
  | nil => simp [ClauseEnergyPolynomial.coeff]
  | cons t ts ih =>
    simp only [evaluate_cons,add_mul,Finset.sum_add_distrib,ih,ClauseEnergyPolynomial.coeff]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum,orthogonal]
    by_cases eq : t.1=s <;> simp [eq]

theorem coefficients_unique (ts us : Terms n) (equal : ∀ x,evaluate x ts=evaluate x us) (s : Finset (Fin n)) :
    ClauseEnergyPolynomial.coeff ts s=ClauseEnergyPolynomial.coeff us s := by
  have eq := coefficient_formula ts s
  simp_rw [equal] at eq
  rw [coefficient_formula] at eq
  exact mul_right_cancel₀ (by positivity : (2:ℤ)^n≠0) eq.symm

theorem coefficient_lift (v : ℤ) (ts : Terms n) (s : Finset (Fin n)) :
    coeff (liftScale v ts) s=v*coeff ts s := by
  induction ts with
  | nil => simp [liftScale,coeff,ClauseEnergyPolynomial.coeff]
  | cons t ts ih =>
    change (if t.1=s then v*t.2 else 0)+coeff (liftScale v ts) s=v*((if t.1=s then t.2 else 0)+coeff ts s)
    rw [ih,mul_add]
    by_cases eq : t.1=s <;> simp [eq]

theorem same_energy_coeff (F G : Formula n)
    (same : ∀ x,EqualityChainCut.violations F x=EqualityChainCut.violations G x) (s : Finset (Fin n)) :
    scale G*coeff (table F) s=scale F*coeff (table G) s := by
  have eq (x : Fin n→Bool) : evaluate x (liftScale (scale G) (table F))=
      evaluate x (liftScale (scale F) (table G)) := by
    simp only [lift_value,table_exact,same]
    ring
  simpa only [← coefficient_lift] using coefficients_unique _ _ eq s

theorem same_energy_support (F G : Formula n)
    (same : ∀ x,EqualityChainCut.violations F x=EqualityChainCut.violations G x) (s : Finset (Fin n)) :
    coeff (table F) s=0 ↔ coeff (table G) s=0 := by
  have e := same_energy_coeff F G same s
  constructor
  · intro z
    rw [z,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (scale_pos F).ne'
  · intro z
    rw [z,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (scale_pos G).ne'

/-- The four clauses forbid the four words of the opposite parity. -/
def xorThree (wanted : Bool) : Formula 3 :=
  [[(0,true),(1,true),(2,wanted)],[(0,true),(1,false),(2,!wanted)],
   [(0,false),(1,true),(2,!wanted)],[(0,false),(1,false),(2,wanted)]]

theorem xorThree_control (want : Bool) :
    scale (xorThree want)=8 ∧ (table (xorThree want)).length=2 ∧
      coeff (table (xorThree want)) ∅=4 ∧
      coeff (table (xorThree want)) Finset.univ=(if want then 4 else -4) ∧
      ∀ x : Fin 3→Bool,(xorThree want).eval x=(parity Finset.univ x==want) := by
  cases want <;> decide

end PhysicalPnp.ClauseWalsh
