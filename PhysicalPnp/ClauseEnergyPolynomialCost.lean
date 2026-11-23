import PhysicalPnp.ClauseEnergyPolynomial

/-! Executable metering for the sparse compiler. Units are record visits,
support comparisons/insertions, and coefficient additions or sign changes.
The bounds concern these finite-set/word operations. -/

namespace PhysicalPnp.ClauseEnergyPolynomial
open Std.Sat
open LocalReferenceSpin (Formula)
open private timesBit keys live from PhysicalPnp.ClauseEnergyPolynomial

def positives (c : CNF.Clause (Fin n)) := (c.filter Prod.snd).length

theorem clause_size (c : CNF.Clause (Fin n)) : (clause c).length=2^positives c := by
  induction c with
  | nil => simp [clause,positives]
  | cons t l ih =>
    obtain ⟨i,b⟩ := t
    cases b <;> simp [clause,timesBit,ih,positives,pow_succ,Nat.mul_two]

private theorem clause_limited (c : CNF.Clause (Fin n)) (W : ℕ) (h : c.length≤W) :
    (clause c).length≤2^W := by
  rw [clause_size]
  exact Nat.pow_le_pow_right (by decide) ((List.length_filter_le ..).trans h)

def Width (F : Formula n) (W : ℕ) := ∀ c∈F, c.length≤W

theorem raw_size (F : Formula n) (W : ℕ) (width : Width F W) : (raw F).length≤ F.length*2^W := by
  induction F with
  | nil => simp [raw]
  | cons c l ih =>
    change (clause c++raw l).length≤_
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    have size := clause_limited c W (width c (by simp))
    have rest := ih (fun t ht=>width t (List.mem_cons_of_mem _ ht))
    omega

structure Meter (α : Type*) where
  value : α
  work : ℕ

def expandMeter : CNF.Clause (Fin n)→Meter (Terms n)
  | [] => ⟨[(∅,1)],1⟩
  | (i,b)::rest =>
    let p := expandMeter rest
    if b then ⟨p.value++timesBit i (-1) p.value,p.work+1+4*p.value.length⟩
    else ⟨timesBit i 1 p.value,p.work+1+3*p.value.length⟩

theorem expand_value (c : CNF.Clause (Fin n)) : (expandMeter c).value=clause c := by
  induction c with
  | nil => rfl
  | cons t l ih => rcases t with ⟨i,b⟩; cases b <;> simp [clause,expandMeter,ih]

theorem expand_work (c : CNF.Clause (Fin n)) (W : ℕ) (h : c.length≤W) :
    (expandMeter c).work≤(c.length+1)*(1+4*2^W) := by
  induction c with
  | nil => simp [expandMeter]
  | cons t l ih =>
    obtain ⟨i,b⟩ := t
    have len : l.length≤W := (Nat.le_succ _).trans h
    have emitted := clause_limited l W len
    have rec := ih len
    cases b <;> simp only [expandMeter,Bool.false_eq_true,ite_false,ite_true,List.length_cons,
      expand_value] <;> nlinarith only [rec,emitted]

def rawMeter : Formula n→Meter (Terms n)
  | [] => ⟨[],1⟩
  | c::l =>
    let p := expandMeter c
    let t := rawMeter l
    ⟨p.value++t.value, p.work+t.work+1+2*p.value.length⟩

theorem raw_value (F : Formula n) : (rawMeter F).value=raw F := by
  induction F with | nil => rfl | cons c l ih => simp [rawMeter,expand_value,ih,raw]

def clauseCharge (W : ℕ) := (W+1)*(1+4*2^W)+1+2*2^W

theorem raw_work (F : Formula n) (W : ℕ) (width : Width F W) :
    (rawMeter F).work≤1+F.length*clauseCharge W := by
  induction F with
  | nil => simp [rawMeter]
  | cons c l ih =>
    have size := width c (by simp)
    have steps := (expand_work c W size).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ size))
    change (expandMeter c).work≤(W+1)*(1+4*2^W) at steps
    have emitted := clause_limited c W size
    have tail := ih (fun t ht=>width t (List.mem_cons_of_mem _ ht))
    simp only [rawMeter,expand_value,List.length_cons,Nat.succ_mul]
    unfold clauseCharge at tail ⊢
    omega

/-- At most one support-equality probe per record. -/
private def findKey (s : Finset (Fin n)) : Terms n→Meter Bool
  | [] => ⟨false,0⟩
  | t::l =>
    if s=t.1 then ⟨true,1⟩ else let r := findKey s l; ⟨r.value,r.work+1⟩

private theorem find_spec (s : Finset (Fin n)) (l : Terms n) :
    (findKey s l).value=true ↔ s∈l.map Prod.fst := by
  induction l with
  | nil => simp [findKey]
  | cons t l ih => by_cases eq : s=t.1 <;> simp [findKey,eq,ih]

private theorem find_work (s : Finset (Fin n)) (l : Terms n) : (findKey s l).work≤l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases eq : s=t.1
    · simp [findKey,eq]
    · simp only [findKey,if_neg eq,List.length_cons]; omega

private def weigh (s : Finset (Fin n)) : Terms n→Meter ℤ
  | [] => ⟨0,0⟩
  | t::l =>
    let z := weigh s l
    ⟨(if t.1=s then t.2 else 0)+z.value,z.work+2⟩

private theorem weigh_spec (s : Finset (Fin n)) (l : Terms n) :
    (weigh s l).value=coeff l s ∧ (weigh s l).work=2*l.length := by
  induction l with
  | nil => simp [weigh,coeff]
  | cons t l ih => simp [weigh,coeff,ih,Nat.mul_succ]

/-- Skip all but the last occurrence of a support. Compute and cache its
coefficient by a single pass over the full raw expansion. The resulting
record order is the one in the public sparse table. -/
private def gather (all : Terms n) : Terms n→Meter (Terms n)
  | [] => ⟨[],0⟩
  | t::l =>
    let tail := gather all l
    let seen := findKey t.1 l
    if seen.value then ⟨tail.value,tail.work+seen.work+1⟩
    else
      let z := weigh t.1 all
      ⟨if z.value=0 then tail.value else (t.1,z.value)::tail.value,
        tail.work+seen.work+z.work+3⟩

private theorem gather_value (all l : Terms n) : (gather all l).value =
    ((keys l).filter (fun s=>coeff all s != 0)).map (fun s=>(s,coeff all s)) := by
  induction l with
  | nil => simp [gather,keys]
  | cons t l ih =>
    by_cases duplicate : t.1∈l.map Prod.fst
    · have yes := (find_spec t.1 l).mpr duplicate
      simpa [gather,keys,yes,List.dedup_cons_of_mem duplicate] using ih
    · have non : (findKey t.1 l).value=false := Bool.eq_false_iff.mpr (fun ok=>duplicate ((find_spec ..).mp ok))
      by_cases zero : coeff all t.1=0 <;>
        simp [gather,keys,non,List.dedup_cons_of_not_mem duplicate,(weigh_spec t.1 all).1,zero,ih,keys]

private theorem gather_work (all l : Terms n) :
    (gather all l).work≤l.length*(2*all.length+l.length+3) := by
  induction l with
  | nil => simp [gather]
  | cons t l ih =>
    have rest := ih.trans (Nat.mul_le_mul_left l.length
      (show 2*all.length+l.length+3 ≤ 2*all.length+(l.length+1)+3 by omega))
    have lookup := find_work t.1 l
    cases v : (findKey t.1 l).value <;>
      simp only [gather,v,Bool.false_eq_true,ite_false,ite_true,(weigh_spec t.1 all).2,List.length_cons] <;>
      nlinarith only [rest,lookup]

def compileMeter (F : Formula n) : Meter (Terms n) :=
  let p := rawMeter F
  let t := gather p.value p.value
  ⟨t.value,p.work+t.work⟩

theorem compiler_value (F : Formula n) : (compileMeter F).value=table F := by
  rw [compileMeter,raw_value,gather_value]; rfl

/-- For M clauses and maximum width W, put N=M·2^W. Expanding costs
at most 1+M·clauseCharge(W) units and collecting costs at most N·(3N+3). -/
theorem compiler_work (F : Formula n) (W : ℕ) (width : Width F W) : let N := F.length*2^W
    (compileMeter F).work≤1+F.length*clauseCharge W+N*(3*N+3) := by
  dsimp only
  have cap := raw_size F W width
  have tail := gather_work (raw F) (raw F)
  have add : 2*(raw F).length+(raw F).length+3 ≤ 3*(F.length*2^W)+3 := by omega
  change (rawMeter F).work+(gather (rawMeter F).value (rawMeter F).value).work≤_
  rw [raw_value]
  exact Nat.add_le_add (raw_work F W width) (tail.trans (Nat.mul_le_mul cap add))

theorem three_clause_work (F : Formula n) (width : Width F 3) :
    (compileMeter F).work≤1+149*F.length+8*F.length*(24*F.length+3) := by
  have h := compiler_work F 3 width
  dsimp [clauseCharge] at h
  nlinarith only [h]

end PhysicalPnp.ClauseEnergyPolynomial
