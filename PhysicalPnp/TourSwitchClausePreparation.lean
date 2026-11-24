import PhysicalPnp.TourSwitchClauseRaw
import PhysicalPnp.ClauseLocalBlocksPack

/-! Build the public successor bank from the original binary file. The meter
counts list-cell visits, array accesses and writes, Boolean operations and
integer arithmetic on individual indices, including quotient and remainder.
The packed-name parser supplies its own word-operation account. -/
namespace PhysicalPnp.TourSwitchClauseRouter.Preparation

open Std.Sat
open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed)
open TourSwitchMerge (Table initial)

/-- Test divisors from `k+1` down through 2, stopping at the first divisor. -/
def noDivisor (p : ℕ) : ℕ → Meter Bool
  | 0 => ⟨true,1⟩
  | k+1 =>
    if p%(k+2)=0 then ⟨false,4⟩ else
      let rest := noDivisor p k
      ⟨rest.value,rest.work+4⟩

theorem noDivisor_iff (p k : ℕ) :
    (noDivisor p k).value=true ↔ ∀ d, 2≤d → d≤k+1 → ¬d∣p := by
  induction k with
  | zero => simp [noDivisor]; omega
  | succ k ih =>
    by_cases hit : p%(k+2)=0
    · simp only [noDivisor,if_pos hit,Bool.false_eq_true,false_iff,not_forall]
      exact ⟨k+2,by omega,by omega,fun h=>h (Nat.dvd_of_mod_eq_zero hit)⟩
    · simp only [noDivisor,if_neg hit,ih]
      constructor
      · intro prior d lo hi hd
        by_cases eq : d=k+2
        · exact hit (Nat.mod_eq_zero_of_dvd (eq ▸ hd))
        · exact prior d lo (by omega) hd
      · intro h d lo hi
        exact h d lo (by omega)

theorem noDivisor_work (p k : ℕ) : (noDivisor p k).work≤4*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [noDivisor]; split <;> dsimp <;> omega

/-- Explicit test used in the ordered Bertrand search. -/
def trial (t p : ℕ) : Meter Bool :=
  if t+1<p then
    let d := noDivisor p (p-2)
    ⟨d.value,d.work+4⟩
  else ⟨false,3⟩

theorem trial_value (t p : ℕ) : (trial t p).value=trialPrime t p := by
  apply Bool.eq_iff_iff.mpr
  by_cases h : t+1<p
  · simp only [trial,h,if_true,trialPrime,decide_eq_true_eq,true_and,noDivisor_iff,
      Nat.prime_def_lt']
    constructor
    · intro ok
      exact ⟨by omega,fun d lo hi=>ok d lo (by omega)⟩
    · intro ok d lo hi
      exact ok.2 d lo (by omega)
  · simp [trial,trialPrime,h]

private theorem trial_work (t p : ℕ) : (trial t p).work≤4*p+5 := by
  unfold trial
  split <;> dsimp
  · have := noDivisor_work p (p-2)
    omega
  · omega

private def first (t : ℕ) : List ℕ → Meter (Option ℕ)
  | [] => ⟨none,1⟩
  | p::ps =>
    let test := trial t p
    if test.value then ⟨some p,test.work+2⟩ else
      let rest := first t ps
      ⟨rest.value,test.work+rest.work+2⟩

private theorem first_value (t : ℕ) (ps : List ℕ) :
    (first t ps).value=ps.find? (trialPrime t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h:trialPrime t p <;> simp [first,trial_value,h,ih]

private theorem first_work (t M : ℕ) (ps : List ℕ) (bound : ∀p∈ps,p≤M) :
    (first t ps).work≤1+ps.length*(4*M+7) := by
  induction ps with
  | nil => simp [first]
  | cons p ps ih =>
    have lp := bound p (List.mem_cons_self)
    have tail := ih (fun x h=>bound x (List.mem_cons_of_mem _ h))
    have here := trial_work t p
    simp only [first,List.length_cons,Nat.add_mul,one_mul]
    split <;> dsimp <;> omega

/-- The range constructor and final option inspection are also charged. -/
def primeReport (t : ℕ) : Meter ℕ :=
  let M := 2*(t+1)
  let r := first t (List.range (M+1))
  ⟨r.value.getD 2,r.work+3*(M+1)+5⟩

theorem prime_value (t : ℕ) : (primeReport t).value=modulus t := by
  simp [primeReport,first_value,modulus]

theorem prime_work (t : ℕ) : (primeReport t).work≤64*(t+1)^2 := by
  let M := 2*(t+1)
  have bound := first_work t M (List.range (M+1))
    (fun _ h=>Nat.le_of_lt_succ (List.mem_range.mp h))
  simp only [List.length_range] at bound
  change (first t (List.range (M+1))).work+3*(M+1)+5≤_
  dsimp [M] at bound ⊢
  nlinarith only [bound,Nat.zero_le t,Nat.zero_le (t*t)]

/-- Count one sign of one dense name, visiting every occurrence once. -/
def signedCount (i : Fin n) (bit : Bool) : CNF.Clause (Fin n) → Meter ℕ
  | [] => ⟨0,1⟩
  | l::ls =>
    let tail := signedCount i bit ls
    ⟨tail.value+(decide (i=l.1) && (bit==l.2)).toNat,tail.work+7⟩

theorem signedCount_value (i : Fin n) (bit : Bool) (c : CNF.Clause (Fin n)) :
    (signedCount i bit c).value=part c i bit := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    cases h:(decide (i=l.1) && (bit==l.2)) <;>
      simp [signedCount,ih,part,List.countP_cons,h]

theorem signedCount_work (i : Fin n) (bit : Bool) (c : CNF.Clause (Fin n)) :
    (signedCount i bit c).work=1+7*c.length := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp only [signedCount,ih,List.length_cons]; omega

private def rowCounts (i : Fin n) (bit : Bool) : CNF (Fin n) → Meter (List ℕ)
  | [] => ⟨[],1⟩
  | c::F =>
    let head := signedCount i bit c
    let tail := rowCounts i bit F
    ⟨head.value::tail.value,head.work+tail.work+3⟩

private theorem rowCounts_value (i : Fin n) (bit : Bool) (F : CNF (Fin n)) :
    (rowCounts i bit F).value=F.map (fun c=>part c i bit) := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [rowCounts,signedCount_value,ih]

private theorem rowCounts_work (i : Fin n) (bit : Bool) (F : CNF (Fin n)) :
    (rowCounts i bit F).work=1+4*F.length+7*(F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [rowCounts,signedCount_work,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- The sentinel has shift zero. Every other entry is the signed literal count
in a public clause. Conversion to an array takes one more linear pass. -/
def offsets (F : CNF (Fin n)) (i : Fin n) (bit : Bool) : Meter (Vector ℕ (F.length+1)) :=
  let counts := rowCounts i bit F
  let data := (0::counts.value).toArray
  let shifts : Vector ℕ (F.length+1) :=
    ⟨data,by simp [data,counts,rowCounts_value]⟩
  ⟨shifts,counts.work+4*(F.length+1)+3⟩

theorem offsets_get (s : ℕ) (F : CNF (Fin n)) (i : Fin n) (bit : Bool) (j : Block F.length) :
    (((offsets F i bit).value.get j : ℕ) : Phase s)=pulse s F i bit j := by
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [offsets,Vector.get,pulse]
  · simp [offsets,Vector.get,pulse,rowCounts_value,List.get_eq_getElem]

/-- At each numbered site the two indices are unpacked by division and remainder.
The modular shift uses one cached entry. The two indices are then packed again. -/
@[noinline] def shiftedTable (s b : ℕ) (ds : Vector ℕ (b+1)) : Table (states s b) :=
  stored (number s b) (rotate (fun j=>(ds.get j : Phase s)))

@[noinline] private def startTable (s b : ℕ) : Table (states s b) :=
  stored (number s b) (rotate (port b s)*bridge s b)

def gateReport (s : ℕ) (F : CNF (Fin n)) (i : Fin n) (bit : Bool) :
    Meter (Table (states s F.length)) :=
  let shifts := offsets F i bit
  let b := F.length
  ⟨shiftedTable s b shifts.value,shifts.work+24*states s b+3*(b+1)+5⟩

theorem gate_value (s : ℕ) (F : CNF (Fin n)) (i : Fin n) (bit : Bool) :
    (gateReport s F i bit).value=stored (number s F.length) (rotate (pulse s F i bit)) := by
  unfold gateReport shiftedTable
  dsimp only
  rw [show (fun j : Block F.length=>((offsets F i bit).value.get j : Phase s))=pulse s F i bit from
    funext (offsets_get s F i bit)]

def gateCost (nrows lits dim : ℕ) := 16+11*nrows+7*lits+24*dim

theorem gate_work (s : ℕ) (F : CNF (Fin n)) (i : Fin n) (bit : Bool) :
    (gateReport s F i bit).work=gateCost F.length (F.map List.length).sum (states s F.length) := by
  simp only [gateReport,offsets,rowCounts_work,gateCost]
  omega

private def pairReport (s : ℕ) (F : CNF (Fin n)) (i : Fin n) :
    Meter (Table (states s F.length) × Table (states s F.length)) :=
  let off := gateReport s F i false
  let on := gateReport s F i true
  ⟨(off.value,on.value),off.work+on.work+3⟩

/-- Allocate the start array, the two arrays per control, and the vector holding
those pairs. Materializing the pair reports also shares the arrays with the meter. -/
def bankReport (s : ℕ) (F : CNF (Fin n)) : Meter (Bank n (states s F.length)) :=
  let b := F.length
  let pairs := Vector.ofFn (pairReport s F)
  let gates := pairs.map (fun r=>r.value)
  let charges := (pairs.toList.map (fun r=>r.work)).sum
  ⟨⟨startTable s b,gates⟩,charges+32*states s b+10*(n+1)+3*(b+1)⟩

theorem bank_value (s : ℕ) (F : CNF (Fin n)) : (bankReport s F).value=build s F := by
  unfold bankReport build startTable
  dsimp only
  congr 1
  apply Vector.ext
  intro i hi
  simp [pairReport,gate_value]

theorem bank_work (s : ℕ) (F : CNF (Fin n)) :
    (bankReport s F).work=
    n*(2*gateCost F.length (F.map List.length).sum (states s F.length)+3)
      +32*states s F.length+10*(n+1)+3*(F.length+1) := by
  simp [bankReport,Vector.toList_ofFn,List.map_ofFn,Function.comp_def,pairReport,gate_work,
    List.ofFn_const,List.sum_replicate_nat,two_mul]

/-- One visit per clause and a length scan per row. -/
def widthReport : CNF (Fin n) → Meter ℕ
  | [] => ⟨0,1⟩
  | c::cs =>
    let k := c.length
    let rest := widthReport cs
    ⟨max k rest.value,rest.work+3*k+5⟩

theorem width_value (F : CNF (Fin n)) : (widthReport F).value=width F := by
  induction F with
  | nil => rfl
  | cons c F ih => exact congrArg (max c.length) ih

theorem width_work (F : CNF (Fin n)) :
    (widthReport F).work=1+5*F.length+3*(F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [widthReport,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- The packed names determine the meaning and order of the public control ports. -/
structure Public where
  input : Packed
  slots : ℕ
  bank : Bank input.names.length (states slots input.formula.length)

def canonical (p : Packed) : Public :=
  ⟨p,slots p.formula,build (slots p.formula) p.formula⟩

def compile (p : Packed) : Meter Public :=
  let m := widthReport p.formula
  let phase := primeReport m.value
  let s := phase.value-1
  let result := bankReport s p.formula
  ⟨⟨p,s,result.value⟩,m.work+phase.work+result.work+5⟩

private theorem selected (F : CNF (Fin n)) :
    (primeReport (widthReport F).value).value-1=slots F := by
  rw [width_value,prime_value]
  rfl

theorem compile_value (p : Packed) : (compile p).value=canonical p := by
  unfold compile canonical
  dsimp only
  rw [selected,bank_value]

/-- Complete public preparation on binary data; parsing failures yield no bank. -/
def prepare (w : Word) : Meter (Option Public) :=
  let decoded := ClauseLocalBlocks.parsePacked w
  match decoded.value with
  | none => ⟨none,decoded.work+1⟩
  | some p =>
    let r := compile p
    ⟨some r.value,decoded.work+r.work+2⟩

theorem prepare_value (w : Word) :
    (prepare w).value=(SpectralRawFormula.parse w).map canonical := by
  cases h:SpectralRawFormula.parse w <;>
    simp [prepare,ClauseLocalBlocks.parsePacked_value,h,compile_value]

/-- For every supplied setting, the fully emitted bank reads the packed CNF
on that same setting. No search over assignments occurs in preparation. -/
theorem prepared_inspect (w : Word) (B : Public) (hit : (prepare w).value=some B)
    (a : Fin B.input.names.length→Bool) :
    inspect B.bank a=true ↔ B.input.formula.eval a=true := by
  rw [prepare_value] at hit
  cases h:SpectralRawFormula.parse w with
  | none => simp [h] at hit
  | some p =>
    simp [h] at hit
    subst B
    exact inspect_iff p.formula a

private theorem compiled_work (w : Word) (p : Packed) (ok : SpectralRawFormula.parse w=some p) :
    (compile p).work≤350*(w.length+1)^3 := by
  let L := w.length
  have n : p.names.length≤L := (raw_sizes w p ok).1
  have d : states (slots p.formula) p.formula.length≤2*(L+1)^2 := (raw_sizes w p ok).2.1
  have packed := (SpectralRawFormula.parse_budget w p ok).2
  have cls : p.formula.length≤L := by dsimp [L]; omega
  have lits : (p.formula.map List.length).sum≤L := by dsimp [L]; omega
  have wide : width p.formula≤L := (width_le _).trans lits
  have modulusWork : (primeReport (width p.formula)).work≤64*(L+1)^2 :=
    (prime_work _).trans (by gcongr)
  have g : gateCost p.formula.length (p.formula.map List.length).sum
      (states (slots p.formula) p.formula.length)≤gateCost L L (2*(L+1)^2) := by
    unfold gateCost
    gcongr
  have bank := bank_work (slots p.formula) p.formula
  have estimate : (bankReport (slots p.formula) p.formula).work≤
      L*(2*gateCost L L (2*(L+1)^2)+3)+32*(2*(L+1)^2)+10*(L+1)+3*(L+1) := by
    rw [bank]
    gcongr
  change (compile p).work≤350*(L+1)^3
  unfold compile
  dsimp only
  rw [selected,width_value,width_work]
  unfold gateCost at estimate
  nlinarith only [estimate,modulusWork,cls,lits,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3)]

/-- Cubic indexed-work budget in the actual raw bit length. This includes dense
name packing, modulus selection, literal scans, and every public successor
cell written before any Boolean setting is supplied. -/
theorem prepare_work (w : Word) : (prepare w).work≤400*(w.length+1)^3 := by
  have parse := ClauseLocalBlocks.parsePacked_work w
  cases h:SpectralRawFormula.parse w with
  | none =>
    simp only [prepare,ClauseLocalBlocks.parsePacked_value,h]
    have pos : 0<(w.length+1)^3 := by positivity
    omega
  | some p =>
    have bank := compiled_work w p h
    simp only [prepare,ClauseLocalBlocks.parsePacked_value,h]
    have pos : 0<(w.length+1)^3 := by positivity
    omega

end PhysicalPnp.TourSwitchClauseRouter.Preparation
