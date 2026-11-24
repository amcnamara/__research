import PhysicalPnp.QuantumCoolingPinned
import Mathlib.Algebra.Order.Ring.Pow

/-! An open preparation of the signed unit-clause ensemble. Visit each
label bit once and overwrite it using its public preferred polarity and a
fresh block of fair coins. Previous label values may be discarded. -/
namespace PhysicalPnp.QuantumCoolingPinned

abbrev Tape (n d : ℕ) := Fin n → Bits d

def emit (want : Bool) (r : Bits d) : Bool :=
  if r=(fun _ => false) then !want else want

def draw (w : Bits n) (r : Tape n d) : Bits n := fun i => emit (w i) (r i)

theorem fair_bits (n d : ℕ) : Fintype.card (Tape n d)=2^(n*d) := by
  simp [Tape, Bits, Fintype.card_fun, pow_mul, Nat.mul_comm n d]

private def probe : Word → Bool × ℕ
  | [] => (true,0)
  | b::bs => let tail := probe bs; ((!b) && tail.1,tail.2+1)

private theorem probe_count (bs : Word) : (probe bs).2=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [probe,ih]

private theorem probe_all (bs : Word) : (probe bs).1=true ↔ ∀ b∈bs,b=false := by
  induction bs with
  | nil => simp [probe]
  | cons b bs ih => cases b <;> simp [probe,ih]

/-- Sequential reader on a list of signed sites with their individual coin words.
It emits one result per site and counts every coin inspection. -/
def sweep : List (Bool×Word) → Word × ℕ
  | [] => ([],0)
  | (want,coins)::sites =>
    let ticket := probe coins
    let tail := sweep sites
    ((if ticket.1 then !want else want)::tail.1,ticket.2+tail.2)

private theorem sweep_count (sites : List (Bool×Word)) :
    (sweep sites).2=(sites.map (fun p => p.2.length)).sum := by
  induction sites with
  | nil => rfl
  | cons p sites ih => rcases p with ⟨w,r⟩; simp [sweep,probe_count,ih]

private theorem sweep_word (sites : List (Bool×Word)) :
    (sweep sites).1=sites.map (fun p => if (probe p.2).1 then !p.1 else p.1) := by
  induction sites with
  | nil => rfl
  | cons p sites ih => rcases p with ⟨w,r⟩; simp [sweep,ih]

theorem sweep_tape (w : Bits n) (r : Tape n d) :
    sweep (List.ofFn fun i => (w i,List.ofFn (r i)))=(List.ofFn (draw w r), n*d) := by
  have ticket (u : Bits d) : (probe (List.ofFn u)).1=decide (u=(fun _ => false)) := by
    apply Bool.eq_iff_iff.mpr
    simp [probe_all,funext_iff]
  apply Prod.ext
  · simp [sweep_word,List.map_ofFn,Function.comp_def,ticket]
    rfl
  · simp [sweep_count,List.map_ofFn,Function.comp_def,List.ofFn_const,Nat.mul_comm]

private theorem one_count (w y : Bool) (d : ℕ) :
    (∑ r : Bits d, if emit w r=y then (1:ℚ) else 0) =
      if y=w then (2:ℚ)^d-1 else 1 := by
  by_cases eq : y=w
  · subst y
    have point (r : Bits d) : (if emit w r=w then (1:ℚ) else 0)=1-(if r=(fun _ => false) then 1 else 0) := by
      by_cases zero : r=(fun _ => false) <;> cases w <;> simp [emit,zero]
    simp [point, Finset.sum_sub_distrib, Fintype.card_fun, Bits]
  · have point (r : Bits d) : (if emit w r=y then (1:ℚ) else 0)=if r=(fun _ => false) then 1 else 0 := by
      by_cases zero : r=(fun _ => false) <;> cases w <;> cases y <;> simp_all [emit]
    simp [point,eq]

/-- Literal probability under the uniform distribution on all n·d input coins. -/
def probability (w x : Bits n) (d : ℕ) : ℚ :=
  (∑ r : Tape n d, if draw w r=x then 1 else 0)/(Fintype.card (Tape n d):ℚ)

private theorem product_rule (w x : Bits n) (d : ℕ) :
    probability w x d=∏ i, (if x i=w i then ((2:ℚ)^d-1) else 1)/(2:ℚ)^d := by
  have eq (r : Tape n d) : (if draw w r=x then (1:ℚ) else 0) =
      ∏ i, if emit (w i) (r i)=x i then (1:ℚ) else 0 := by
    rw [Fintype.prod_ite_zero]
    simp [draw,funext_iff]
  unfold probability
  simp only [eq, ← Fintype.prod_sum (fun i (v : Bits d) => if emit (w i) v=x i then (1:ℚ) else 0),
    one_count, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [Tape, Bits, Fintype.card_fun]

def fugacity (d : ℕ) : ℚ := 1/((2:ℚ)^d-1)

theorem exact_bath (w x : Bits n) (d : ℕ) (pos : 0<d) :
    probability w x d=(fugacity d)^HotReadout.violations (formula w) x /
      Gibbs.partition (HotReadout.violations (formula w)) (fugacity d) := by
  have nonzero : (2:ℚ)^d≠0 := by positivity
  have larger : (1:ℚ)<2^d := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt pos)
  have den : (∏ _ : Fin n, (1+fugacity d))=(1+fugacity d)^n := by simp
  rw [product_rule, weight, partition, ← den, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have difference : (2:ℚ)^d-1≠0 := sub_ne_zero.mpr larger.ne'
  have units : (1:ℚ)+fugacity d=(2:ℚ)^d/((2:ℚ)^d-1) := by
    unfold fugacity
    field_simp
  rw [units]
  by_cases hit : x i=w i <;> simp only [hit, if_true, if_false, fugacity] <;> field_simp

theorem success (w : Bits n) (d : ℕ) :
    probability w w d=(1-1/(2:ℚ)^d)^n := by
  rw [product_rule]
  simp [sub_div]

/-- One more than the binary logarithm of five times n suffices. -/
def depth (n : ℕ) := (5*n).log2+1

theorem tickets (n : ℕ) : 5*n≤2^(depth n) := Nat.le_of_lt Nat.lt_log2_self

theorem four_fifths (w : Bits n) : 4/5≤probability w w (depth n) := by
  rw [success]
  let D := (2:ℚ)^depth n
  have high : 5*(n:ℚ)≤D := by dsimp [D]; exact_mod_cast tickets n
  have dpos : 0<D := by dsimp [D]; positivity
  have atLeast : 1≤D := one_le_pow₀ (by norm_num)
  have small : (1:ℚ)/D≤1 := (div_le_one dpos).mpr atLeast
  have per : (n:ℚ)/D≤1/5 := (div_le_div_iff₀ dpos (by norm_num)).mpr (by linarith)
  have bern := one_add_mul_le_pow (a:=-(1/D)) (show -2≤-(1/D) by linarith) n
  have identity : (n:ℚ)*(1/D)=(n:ℚ)/D := by ring
  change 4/5≤(1-1/D)^n
  rw [sub_eq_add_neg]
  calc
    (4/5:ℚ) ≤ 1+(n:ℚ)*(-(1/D)) := by rw [mul_neg,identity]; linarith
    _ ≤ _ := bern

theorem hundred_bath (w : Bits 100) : depth 100=9 ∧ 100*depth 100=900 ∧ fugacity 9=1/511 ∧
    4/5≤probability w w 9 ∧ probability w w 9=(511/512)^100 := by
  have lo : 8≤(5*100).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have hi : (5*100).log2<9 := (Nat.log2_lt (by decide)).mpr (by decide)
  have d : depth 100=9 := by unfold depth; omega
  refine ⟨d, by rw [d], by norm_num [fugacity], d ▸ four_fifths w, ?_⟩
  rw [success]
  norm_num

end PhysicalPnp.QuantumCoolingPinned
