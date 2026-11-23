import PhysicalPnp.ClauseEnergyPolynomial

/-! Executable metering for the sparse compiler. Units are record visits,
support comparisons/insertions, and coefficient additions or sign changes.
The bounds concern these finite-set/word operations. -/

namespace PhysicalPnp.ClauseEnergyPolynomial
open Std.Sat
open LocalReferenceSpin (Formula)
open private timesBit keys live coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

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

private theorem clause_records (c : CNF.Clause (Fin n)) : ∀ t∈clause c,
    t.1.card≤c.length ∧ (t.2=1 ∨ t.2 = -1) := by
  induction c with
  | nil => simp [clause]
  | cons l rest ih =>
    obtain ⟨i,b⟩ := l
    have multiplied (z : ℤ) (unit : z=1 ∨ z = -1) (t) (ht : t∈timesBit i z (clause rest)) :
        t.1.card≤rest.length+1 ∧ (t.2=1 ∨ t.2 = -1) := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      refine ⟨(Finset.card_insert_le i u.1).trans (Nat.succ_le_succ (ih u hu).1),?_⟩
      rcases (ih u hu).2 with h|h <;> rcases unit with rfl|rfl <;> simp [h]
    cases b
    · exact multiplied 1 (Or.inl rfl)
    · intro t ht
      rcases List.mem_append.mp ht with orig|mul
      · exact ⟨(ih t orig).1.trans (Nat.le_succ _),(ih t orig).2⟩
      · exact multiplied (-1) (Or.inr rfl) t mul

private theorem raw_records (F : Formula n) (W : ℕ) (width : Width F W) (t : Term n) (ht : t∈raw F) :
    t.1.card≤W ∧ (t.2=1 ∨ t.2 = -1) := by
  obtain ⟨c,mem,h⟩ := List.mem_flatMap.mp ht
  exact ⟨(clause_records c t h).1.trans (width c mem),(clause_records c t h).2⟩

private theorem coefficient_bound (l : Terms n) (unit : ∀ t∈l, t.2=1 ∨ t.2 = -1) (s : Finset (Fin n)) :
    |coeff l s|≤(l.length:ℤ) := by
  induction l with
  | nil => simp [coeff]
  | cons t l ih =>
    have bound := ih (fun u hu=>unit u (List.mem_cons_of_mem _ hu))
    have head : |if t.1=s then t.2 else 0|≤(1:ℤ) := by
      rcases unit t List.mem_cons_self with h|h <;> by_cases z : t.1=s <;> simp [h,z]
    change |(if t.1=s then t.2 else 0)+coeff l s| ≤ _
    apply (abs_add_le ..).trans
    simp only [List.length_cons,Nat.cast_add_one]
    omega

theorem record_bounds (F : Formula n) (W : ℕ) (width : Width F W) (s : Finset (Fin n)) (k : ℤ)
    (mem : (s,k)∈table F) : s.card≤W ∧ |k|≤(F.length*2^W:ℕ) := by
  obtain ⟨co,nz⟩ := (nonzero_coeff _ _ _).mp mem
  have occurs : s∈(raw F).map Prod.fst := by
    by_contra missing
    exact nz (co.symm.trans (coeff_absent _ _ missing))
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp occurs
  refine ⟨(raw_records F W width u hu).1,?_⟩
  rw [←co]
  exact (coefficient_bound _ (fun v hv=>(raw_records F W width v hv).2) _).trans
    (by exact_mod_cast raw_size F W width)

theorem table_size (F : Formula n) : (table F).length≤(raw F).length := by
  simp only [table,collect,List.length_map,live,keys]
  exact (List.length_filter_le ..).trans ((List.dedup_sublist _).length_le.trans_eq (List.length_map ..))

/-- Cost of materializing a requested output bit from the sparse table. -/
def choiceMeter (t : Terms n) (i : Fin n) : Meter Bool :=
  let v := weigh {i} t
  ⟨decide (v.value<0),v.work+1⟩

theorem choice_meter (t : Terms n) (i : Fin n) :
    (choiceMeter t i).value=choose t i ∧ (choiceMeter t i).work=2*t.length+1 := by
  simp [choiceMeter,choose,weigh_spec]

private def checkClause (t : Terms n) : CNF.Clause (Fin n) → Meter Bool
  | [] => ⟨false,1⟩
  | (i,b)::l =>
    let a := choiceMeter t i
    let r := checkClause t l
    ⟨(a.value==b) || r.value,r.work+a.work+2⟩

private theorem check_clause (t : Terms n) (c : CNF.Clause (Fin n)) :
    (checkClause t c).value=c.eval (choose t) ∧ (checkClause t c).work=1+c.length*(2*t.length+3) := by
  induction c with
  | nil => simp [checkClause,CNF.Clause.eval]
  | cons entry c ih =>
    obtain ⟨i,b⟩ := entry
    simp [checkClause,choice_meter,ih,CNF.Clause.eval]
    ring

private def checkFormula (t : Terms n) : Formula n → Meter Bool
  | [] => ⟨true,1⟩
  | c::l =>
    let v := checkClause t c
    let r := checkFormula t l
    ⟨v.value && r.value,v.work+r.work+2⟩

private theorem check_formula (t : Terms n) (F : Formula n) : (checkFormula t F).value=F.eval (choose t) ∧
    (checkFormula t F).work=1+3*F.length+LocalReferenceSpin.literalCount F*(2*t.length+3) := by
  induction F with
  | nil => simp [checkFormula,CNF.eval,LocalReferenceSpin.literalCount]
  | cons c l ih =>
    simp [checkFormula,check_clause,ih,CNF.eval,LocalReferenceSpin.literalCount,List.sum_cons]
    ring

private def smallMeter : Terms n→Meter Bool
  | [] => ⟨true,1⟩
  | t::ts =>
    let r := smallMeter ts
    ⟨decide (t.1.card≤1) && r.value,r.work+2⟩

private theorem small_meter (t : Terms n) : (smallMeter t).value=small t ∧ (smallMeter t).work=1+2*t.length := by
  induction t with
  | nil => simp [smallMeter,small]
  | cons x t ih => simp [smallMeter,ih,small,Nat.mul_succ,add_assoc]

def solveMeter (F : Formula n) : Meter (Answer n) :=
  let p := compileMeter F
  let check := checkFormula p.value F
  if check.value then ⟨.found (choose p.value),p.work+check.work+1⟩
  else
    let aff := smallMeter p.value
    ⟨if aff.value then .unsat else .unknown,p.work+check.work+aff.work+2⟩

theorem solver_value (F : Formula n) : (solveMeter F).value=solve F := by
  simp only [solveMeter,compiler_value,(check_formula ..).1,(small_meter ..).1,solve]
  split <;> rfl

private theorem literal_bound (F : Formula n) (W : ℕ) (width : Width F W) :
    LocalReferenceSpin.literalCount F≤F.length*W := by
  induction F with
  | nil => simp [LocalReferenceSpin.literalCount]
  | cons c l ih =>
    have cc := width c (by simp)
    have tail := ih (fun t ht=>width t (List.mem_cons_of_mem _ ht))
    change c.length+LocalReferenceSpin.literalCount l≤(l.length+1)*W
    rw [Nat.add_mul,one_mul]; omega

/-- Includes exact verification of the candidate in the original public
clauses and the affine check. A returned assignment is a function; the
separate choice_meter theorem prices each later output-bit request. -/
theorem solver_work_three (F : Formula n) (width : Width F 3) :
    (solveMeter F).work≤250*(F.length+1)^2 := by
  have base := three_clause_work F width
  have size : (table F).length≤8*F.length := by
    simpa [Nat.mul_comm] using (table_size F).trans (raw_size F 3 width)
  have lits : LocalReferenceSpin.literalCount F≤3*F.length := by
    simpa [Nat.mul_comm] using literal_bound F 3 width
  have tests := Nat.mul_le_mul lits (show 2*(table F).length+3≤16*F.length+3 by omega)
  simp only [solveMeter,compiler_value,(check_formula ..).2,(small_meter ..).2]
  split <;> dsimp only <;> nlinarith only [base,size,tests]

end PhysicalPnp.ClauseEnergyPolynomial
