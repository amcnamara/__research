import PhysicalPnp.ClauseProductMean
import PhysicalPnp.ClauseViolationMomentsCost

/-! Integer evaluation of a product mean with common denominator `D`.
For each dense site a single pass through the current clause detects both
polarities. Unmentioned sites contribute `D`, keeping a common scale `D^n`. -/
namespace PhysicalPnp.ClauseProductMeanInteger

open LocalReferenceSpin (Formula)
open Std.Sat

def bias (D : ℕ) (u : Fin n → ℕ) (i : Fin n) : ℚ := (u i:ℚ)/D

structure Flags where
  pos : Bool
  neg : Bool
  reads : ℕ
  deriving Repr

def scan (i : Fin n) : CNF.Clause (Fin n) → Flags
  | [] => ⟨false,false,0⟩
  | (j,b)::c =>
    let tail := scan i c
    if j=i then
      if b then ⟨true,tail.neg,tail.reads+1⟩ else ⟨tail.pos,true,tail.reads+1⟩
    else { tail with reads := tail.reads+1 }

theorem scan_spec (c : CNF.Clause (Fin n)) (i : Fin n) :
    ((scan i c).pos = decide ((i,true)∈c)) ∧ ((scan i c).neg = decide ((i,false)∈c)) ∧
      (scan i c).reads = c.length := by
  induction c with
  | nil => simp [scan]
  | cons p c ih =>
    obtain ⟨j,b⟩ := p
    by_cases h : j=i
    · subst j; cases b <;> simp [scan,ih.1,ih.2.1,ih.2.2]
    · cases b <;> simp [scan,h,Ne.symm h,ih.1,ih.2.1,ih.2.2]

def factor (D u : ℕ) (f : Flags) : ℕ :=
  if f.pos then (if f.neg then 0 else D-u) else (if f.neg then u else D)

theorem factor_le (D u : ℕ) (hu : u≤D) (f : Flags) : factor D u f ≤ D := by
  unfold factor
  split <;> split <;> omega

theorem factor_eq (c : CNF.Clause (Fin n)) (D : ℕ) (u : Fin n → ℕ) (pos : 0<D) (i : Fin n)
    (bound : u i≤D) : (factor D (u i) (scan i c) : ℚ) =
      (D:ℚ) * ClauseProductMean.slot c (bias D u) i := by
  have nonzero : (D:ℚ)≠0 := by exact_mod_cast pos.ne'
  obtain ⟨yes,no,_⟩ := scan_spec c i
  by_cases p : (i,true)∈c <;> by_cases m : (i,false)∈c <;>
    simp [factor,yes,no,p,m,ClauseProductMean.slot,ClauseProductMean.allowed,
      ClauseProductMean.bitMass,bias,Nat.cast_sub bound,nonzero] <;> field_simp

/-- The counters record inspected literal records, integer products, and the
integer additions that combine clause numerators. -/
structure Report where
  value : ℕ
  reads : ℕ
  products : ℕ
  additions : ℕ
  deriving Repr

def multiply (c : CNF.Clause (Fin n)) (D : ℕ) (u : Fin n → ℕ) : List (Fin n) → Report
  | [] => ⟨1,0,0,0⟩
  | i::is =>
    let f := scan i c
    let tail := multiply c D u is
    ⟨factor D (u i) f * tail.value, f.reads+tail.reads, tail.products+1, 0⟩

theorem product_value (c : CNF.Clause (Fin n)) (D : ℕ) (u : Fin n → ℕ) (is : List (Fin n)) :
    (multiply c D u is).value = (is.map (fun i=>factor D (u i) (scan i c))).prod := by
  induction is <;> simp [multiply, *]

theorem product_cost (c : CNF.Clause (Fin n)) (D : ℕ) (u : Fin n → ℕ) (is : List (Fin n)) :
    (multiply c D u is).reads=is.length*c.length ∧ (multiply c D u is).products=is.length := by
  induction is with
  | nil => simp [multiply]
  | cons i is ih => simp [multiply,ih.1,ih.2,(scan_spec c i).2.2,Nat.succ_mul,Nat.add_comm]

/-- This also bounds every intermediate product in a clause evaluation. -/
theorem product_le (c : CNF.Clause (Fin n)) (D : ℕ) (u : Fin n → ℕ) (bounds : ∀i, u i≤D)
    (is : List (Fin n)) : (multiply c D u is).value ≤ D^is.length := by
  induction is with
  | nil => simp [multiply]
  | cons i is ih =>
    simp only [multiply,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (factor_le D _ (bounds i) _) ih

def clause (c : CNF.Clause (Fin n)) (D : ℕ) (u : Fin n → ℕ) := multiply c D u (List.finRange n)

theorem clause_le (c : CNF.Clause (Fin n)) (D : ℕ) (u : Fin n → ℕ) (bounds : ∀i, u i≤D) :
    (clause c D u).value ≤ D^n := by simpa [clause] using product_le c D u bounds (List.finRange n)

open private unmentioned from PhysicalPnp.ClauseProductMean

theorem clause_eq (c : CNF.Clause (Fin n)) (D : ℕ) (u : Fin n → ℕ) (pos : 0<D) (bounds : ∀i, u i≤D) :
    ((clause c D u).value : ℚ) = (D:ℚ)^n * ClauseProductMean.clause c (bias D u) := by
  rw [clause,product_value,← List.ofFn_eq_map,List.prod_ofFn,Nat.cast_prod]
  simp_rw [factor_eq c D u pos _ (bounds _)]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  exact (Finset.prod_subset (Finset.subset_univ _) (fun _ _ h=>unmentioned c (bias D u) h)).symm

def evaluate (D : ℕ) (u : Fin n → ℕ) : Formula n → Report
  | [] => ⟨0,0,0,0⟩
  | c::cs =>
    let head := clause c D u
    let tail := evaluate D u cs
    ⟨head.value+tail.value,head.reads+tail.reads,head.products+tail.products,tail.additions+1⟩

def scaled (F : Formula n) (D : ℕ) (u : Fin n → ℕ) := (evaluate D u F).value

theorem scaled_eq (F : Formula n) (D : ℕ) (u : Fin n → ℕ) (pos : 0<D) (bounds : ∀i, u i≤D) :
    (scaled F D u : ℚ) = (D:ℚ)^n * ClauseProductMean.mean F (bias D u) := by
  induction F with
  | nil => simp [scaled,evaluate,ClauseProductMean.mean]
  | cons c F ih =>
    change (((clause c D u).value+scaled F D u : ℕ):ℚ) =
      _*(ClauseProductMean.clause c (bias D u)+ClauseProductMean.mean F (bias D u))
    rw [Nat.cast_add,clause_eq _ _ _ pos bounds,ih,mul_add]

theorem scaled_le (F : Formula n) (D : ℕ) (u : Fin n → ℕ) (bounds : ∀i, u i≤D) :
    scaled F D u ≤ F.length*D^n := by
  induction F with
  | nil => simp [scaled,evaluate]
  | cons c F ih =>
    change (clause c D u).value+scaled F D u ≤ (F.length+1)*D^n
    have cap := clause_le c D u bounds
    rw [Nat.succ_mul]
    omega

theorem scaled_bits (F : Formula n) (D : ℕ) (u : Fin n → ℕ) (bounds : ∀i, u i≤D) :
    (scaled F D u).size ≤ n*D.size+F.length.size := by
  apply Nat.size_le.mpr
  calc
    _ ≤ F.length*D^n := scaled_le F D u bounds
    _ ≤ F.length*(2^D.size)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_size_self _).le _)
    _ < 2^F.length.size*(2^D.size)^n := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    _ = 2^(n*D.size+F.length.size) := by rw [←pow_mul,←pow_add]; congr 1; ring

theorem dyadic_bits (F : Formula n) (k : ℕ) (u : Fin n → ℕ) (bounds : ∀i, u i≤2^k) :
    (scaled F (2^k) u).size ≤ n*k+F.length.size := by
  apply Nat.size_le.mpr
  calc
    _ ≤ F.length*(2^k)^n := scaled_le F _ u bounds
    _ < 2^F.length.size*(2^k)^n := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    _ = 2^(n*k+F.length.size) := by rw [←pow_mul,←pow_add]; congr 1; ring

theorem cost (F : Formula n) (D : ℕ) (u : Fin n → ℕ) :
    (evaluate D u F).reads = n*ClauseViolationMoments.literalCount F ∧
    (evaluate D u F).products = n*F.length ∧ (evaluate D u F).additions = F.length := by
  induction F with
  | nil => simp [evaluate,ClauseViolationMoments.literalCount]
  | cons c F ih =>
    obtain ⟨r,p,a⟩ := ih
    obtain ⟨cr,cp⟩ := product_cost c D u (List.finRange n)
    simp [evaluate,clause,r,p,a,cr,cp,ClauseViolationMoments.literalCount,Nat.mul_add,Nat.add_comm]

end PhysicalPnp.ClauseProductMeanInteger
