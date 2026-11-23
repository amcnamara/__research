import PhysicalPnp.IsingSyndromeVerifier
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Exact factorization at a shared spin and a signed triangle-cactus algorithm.
The zero-field articulation identity is also used by
[Likhosherstov, Maximov and Chertkov](https://proceedings.mlr.press/v97/likhosherstov19a.html). -/
namespace PhysicalPnp.IsingArticulation

open IsingSyndrome (Bits)
open Polynomial

def weight {A R : Type*} [Fintype A] [CommSemiring R] (E : A → ℕ) (z : R) : R := ∑ a, z^(E a)
def multiplicity {A : Type*} [Fintype A] (E : A → ℕ) (j : ℕ) := Fintype.card {a // E a=j}

theorem coefficient [Fintype A] (E : A → ℕ) (j : ℕ) :
    (weight E (X : ℕ[X])).coeff j = multiplicity E j := by
  simp only [weight, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, multiplicity,
    Fintype.card_subtype, Finset.card_filter]
  simp [eq_comm]

/-- The block has no access to the rest of the graph except the value of its one shared spin. -/
def joined (base : A → ℕ) (shared : A → Bool) (block : Bool → B → ℕ) (s : A × B) :=
  base s.1 + block (shared s.1) s.2

theorem join_weight [Fintype A] [Fintype B] {R : Type*} [CommSemiring R]
    (base : A → ℕ) (shared : A → Bool) (block : Bool → B → ℕ) (reverse : (b : Bool) → B ≃ B)
    (invariant : ∀ b x, block b (reverse b x) = block false x) (z : R) :
    weight (joined base shared block) z = weight base z * weight (block false) z := by
  have pin (b : Bool) : (∑ x, z^(block b x)) = ∑ x, z^(block false x) := by
    rw [← (reverse b).sum_comp (fun x => z^(block b x))]
    simp only [invariant]
  simp only [weight, Fintype.sum_prod_type, joined, pow_add, ← Finset.mul_sum, pin, Finset.sum_mul]

theorem join_spectrum [Fintype A] [Fintype B]
    (base : A → ℕ) (shared : A → Bool) (block : Bool → B → ℕ) (reverse : (b : Bool) → B ≃ B)
    (invariant : ∀ b x, block b (reverse b x) = block false x) (j : ℕ) :
    multiplicity (joined base shared block) j =
      ∑ q ∈ Finset.antidiagonal j, multiplicity base q.1 * multiplicity (block false) q.2 := by
  rw [← coefficient, join_weight base shared block reverse invariant, Polynomial.coeff_mul]
  simp only [coefficient]

def flipBits (b : Bool) : Bits n ≃ Bits n where
  toFun x i := b ^^ x i
  invFun x i := b ^^ x i
  left_inv x := by funext i; change (b ^^ (b ^^ x i)) = x i; cases b <;> cases x i <;> rfl
  right_inv x := by funext i; change (b ^^ (b ^^ x i)) = x i; cases b <;> cases x i <;> rfl

/-- Raw signed equality bonds all touch two true spin variables, with the root at index zero. -/
def blockCost (es : List (IsingSyndrome.Edge (n+1))) (b : Bool) (x : Bits n) :=
  (es.filter (fun e => e.bad (Fin.cons b x))).length

theorem block_reversal (es : List (IsingSyndrome.Edge (n+1))) (b : Bool) (x : Bits n) :
    blockCost es b (flipBits b x) = blockCost es false x := by
  have coord (i : Fin (n+1)) : Fin.cons (α := fun _ : Fin (n+1) => Bool) b (flipBits b x) i = (b ^^ Fin.cons (α := fun _ : Fin (n+1) => Bool) false x i) := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · cases b <;> rfl
    · rfl
  have bond (e : IsingSyndrome.Edge (n+1)) : e.bad (Fin.cons b (flipBits b x)) = e.bad (Fin.cons false x) := by
    simp only [IsingSyndrome.Edge.bad, coord]
    have cancel : ∀ a c d j : Bool, ((a ^^ c) ^^ (a ^^ d) ^^ j) = (c ^^ d ^^ j) := by decide
    exact cancel ..
  simp only [blockCost, bond]

theorem raw_join [Fintype A] (base : A → ℕ) (shared : A → Bool) (es : List (IsingSyndrome.Edge (n+1)))
    (z : ℚ) : Gibbs.partition (joined base shared (blockCost es)) z =
      Gibbs.partition base z * Gibbs.partition (blockCost es false) z :=
  join_weight base shared (blockCost es) flipBits (block_reversal es) z

theorem raw_convolution [Fintype A] (base : A → ℕ) (shared : A → Bool)
    (es : List (IsingSyndrome.Edge (n+1))) (j : ℕ) :
    multiplicity (joined base shared (blockCost es)) j =
      ∑ q ∈ Finset.antidiagonal j, multiplicity base q.1 * multiplicity (blockCost es false) q.2 :=
  join_spectrum base shared (blockCost es) flipBits (block_reversal es) j


/-- The unpinned block contributes twice the single pinned sector. The factor of two is
written multiplicatively so the identity also holds for energy-enumerator polynomials. -/
theorem free_block {R : Type*} [CommSemiring R] [Fintype B]
    (block : Bool → B → ℕ) (reverse : Bool → B ≃ B)
    (invariant : ∀ b x, block b (reverse b x) = block false x) (z : R) :
    weight (fun q : Bool × B => block q.1 q.2) z = 2*weight (block false) z := by
  have h : weight (block true) z = weight (block false) z := by
    unfold weight
    rw [← (reverse true).sum_comp (fun x => z^(block true x))]
    simp only [invariant]
  unfold weight at h ⊢
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h,two_mul]

theorem free_raw_join [Fintype A] (base : A → ℕ) (shared : A → Bool)
    (es : List (IsingSyndrome.Edge (n+1))) (z : ℚ) :
    2*Gibbs.partition (joined base shared (blockCost es)) z =
      Gibbs.partition base z * Gibbs.partition (fun q : Bool × Bits n => blockCost es q.1 q.2) z := by
  rw [raw_join]
  change 2*(weight base z*weight (blockCost es false) z) = weight base z*weight _ z
  rw [free_block (blockCost es) flipBits (block_reversal es)]; ring

abbrev Signs := Bool × Bool × Bool
abbrev Pair := Bool × Bool
abbrev Sites (n : ℕ) := Option (Fin n × Bool)
abbrev Pinned (n : ℕ) := Fin n → Pair

def spin (root : Bool) (x : Pinned n) : Sites n → Bool
  | none => root
  | some (i,b) => if b then (x i).2 else (x i).1

def oddSign (s : Signs) := s.1 ^^ s.2.1 ^^ s.2.2
def defect (s a b : Bool) := a ^^ b ^^ s
def unitCost (s a b : Bool) : ℕ := if defect s a b then 1 else 0

def triangle (s : Signs) (a : Bool) (v : Pair) :=
  unitCost s.1 a v.1 + unitCost s.2.1 v.1 v.2 + unitCost s.2.2 v.2 a

private def flipPair (b : Bool) : Pair ≃ Pair where
  toFun x := (b ^^ x.1,b ^^ x.2)
  invFun x := (b ^^ x.1,b ^^ x.2)
  left_inv x := by rcases x with ⟨u,v⟩; cases b <;> cases u <;> cases v <;> rfl
  right_inv x := by rcases x with ⟨u,v⟩; cases b <;> cases u <;> cases v <;> rfl

private theorem triangle_flip : ∀ s : Signs, ∀ b : Bool, ∀ x : Pair,
    triangle s b (flipPair b x) = triangle s false x := by decide

theorem triangle_weight {R : Type*} [CommSemiring R] (s : Signs) (z : R) :
    weight (triangle s false) z = if oddSign s then 3*z+z^3 else 1+3*z^2 := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [weight, Fintype.sum_prod_type, Fintype.sum_bool, triangle, oddSign, unitCost, defect] <;> ring

/-- Each attachment shares its selected old vertex, creating two new vertices and three actual signed bonds. -/
inductive Cactus : ℕ → Type where
  | root : Cactus 0
  | attach {n : ℕ} (tail : Cactus n) (shared : Sites n) (signs : Signs) : Cactus (n+1)

def energy : {n : ℕ} → Cactus n → Bool → Pinned n → ℕ
  | _, .root, _, _ => 0
  | _, .attach C site s, b, x => energy C b (Fin.tail x) + triangle s (spin b (Fin.tail x) site) (x 0)

abbrev Link (V : Type*) := V × V × Bool

def asBond (e : Link V) : IsingGates.Bond V := ⟨.spin e.1 false,.spin e.2.1 e.2.2⟩

theorem physical_bond (e : Link V) (x : V → Bool) :
    (asBond e).cost x = unitCost e.2.2 (x e.1) (x e.2.1) := by
  simp only [asBond, IsingGates.Bond.cost, IsingGates.Lit.eval_spin, Bool.false_eq_true, if_false,
    HotChain.mismatch, unitCost, defect]
  have binary : ∀ a b s : Bool, (if a=(if s then !b else b) then (0:ℕ) else 1) =
      (if a ^^ b ^^ s then 1 else 0) := by decide
  exact binary ..

def older : Sites n → Sites (n+1) := Option.map (fun p => (p.1.succ,p.2))

def raiseLink (e : Link (Sites n)) : Link (Sites (n+1)) := (older e.1,older e.2.1,e.2.2)

def records : {n : ℕ} → Cactus n → List (Link (Sites n))
  | _, .root => []
  | _, .attach C site s =>
    let a := older site
    let u := some (0,false)
    let v := some (0,true)
    [(a,u,s.1),(u,v,s.2.1),(v,a,s.2.2)] ++
      (records C).map raiseLink

theorem record_energy (C : Cactus n) (b : Bool) (x : Pinned n) :
    ((records C).map (fun e => (asBond e).cost (spin b x))).sum = energy C b x := by
  induction C with
  | root => rfl
  | attach C a s ih =>
    have old (i) : spin b x (older i) = spin b (Fin.tail x) i := by cases i <;> rfl
    simp only [records, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, physical_bond, raiseLink, old]
    simp only [physical_bond] at ih
    rw [ih (Fin.tail x)]
    change _ = energy C b (Fin.tail x) + triangle s _ _
    dsimp [triangle,spin]
    omega

theorem record_count (C : Cactus n) : (records C).length=3*n := by
  induction C <;> simp [records, *]; omega

theorem vertex_count (n : ℕ) : Fintype.card (Sites n) = 2*n+1 := by
  simp [Sites, Nat.mul_comm]

def frustrated : {n : ℕ} → Cactus n → ℕ
  | _, .root => 0
  | _, .attach C _ s => frustrated C + if oddSign s then 1 else 0

theorem frustrated_le (C : Cactus n) : frustrated C ≤ n := by
  induction C with
  | root => rfl
  | attach C a s ih => simp only [frustrated]; split <;> omega

private theorem weight_step {R : Type*} [CommSemiring R] (C : Cactus n) (site : Sites n)
    (s : Signs) (b : Bool) (z : R) :
    weight (energy (.attach C site s) b) z = weight (energy C b) z * weight (triangle s false) z := by
  let e : Pinned n × Pair ≃ Pinned (n+1) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Pair))
  have rel (q : Pinned n × Pair) : energy (.attach C site s) b (e q) =
      joined (energy C b) (fun x => spin b x site) (triangle s) q := by
    change energy C b (Fin.tail (Fin.cons (α := fun _ : Fin (n+1) => Pair) q.2 q.1)) + triangle s (spin b (Fin.tail (Fin.cons (α := fun _ : Fin (n+1) => Pair) q.2 q.1)) site) ((Fin.cons (α := fun _ : Fin (n+1) => Pair) q.2 q.1) 0) = _
    simp only [Fin.tail_cons, Fin.cons_zero, joined]
  calc weight (energy (.attach C site s) b) z = weight (joined (energy C b) (fun x => spin b x site) (triangle s)) z := by
         unfold weight
         rw [← e.sum_comp (fun x => z^(energy (.attach C site s) b x))]
         simp only [rel]
       _ = _ := join_weight _ _ _ flipPair (triangle_flip s) z

/-- Exact polynomial for every pinned energy level, and the partition at any fugacity. -/
theorem cactus_weight {R : Type*} [CommSemiring R] (C : Cactus n) (b : Bool) (z : R) :
    weight (energy C b) z = (1+3*z^2)^(n-frustrated C) * (3*z+z^3)^(frustrated C) := by
  induction C with
  | root => simp [weight, energy, frustrated, Pinned]
  | @attach m C site s ih =>
    rw [weight_step, ih, triangle_weight, frustrated]
    cases h : oddSign s with
    | true => simp [Nat.add_sub_add_right, pow_succ, mul_assoc]
    | false =>
      have diff : m+1-frustrated C=m-frustrated C+1 := by have := frustrated_le C; omega
      simp only [Bool.false_eq_true, if_false, Nat.add_zero, diff, pow_succ]
      ring


theorem cycle_excess (C : Cactus n) :
    (records C).length + 1 - Fintype.card (Sites n) = n := by
  rw [record_count, vertex_count]; omega


/-- Actual violated-bond bits in the cyclic order used in the three bond records. -/
def defects (s : Signs) (a : Bool) (v : Pair) : Signs :=
  (defect s.1 a v.1,defect s.2.1 v.1 v.2,defect s.2.2 v.2 a)

private def invertRow (s : Signs) (a : Bool) (w : Signs) : Pair :=
  let u := a ^^ s.1 ^^ w.1
  (u,u ^^ s.2.1 ^^ w.2.1)

private theorem row_parity : ∀ s : Signs, ∀ a : Bool, ∀ v : Pair,
    oddSign (defects s a v) = oddSign s := by decide

private theorem row_left : ∀ s : Signs, ∀ a : Bool, ∀ v : Pair, invertRow s a (defects s a v)=v := by decide

private theorem row_right : ∀ s : Signs, ∀ a : Bool, ∀ w : Signs,
    oddSign w=oddSign s → defects s a (invertRow s a w)=w := by decide

def signRows : {n : ℕ} → Cactus n → Fin n → Signs
  | _, .root => Fin.elim0
  | _, .attach C _ s => Fin.cons s (signRows C)

def defectRows : {n : ℕ} → Cactus n → Bool → Pinned n → Fin n → Signs
  | _, .root, _, _ => Fin.elim0
  | _, .attach C site s, b, x =>
    Fin.cons (defects s (spin b (Fin.tail x) site) (x 0)) (defectRows C b (Fin.tail x))

def reassemble : {n : ℕ} → Cactus n → Bool → (Fin n → Signs) → Pinned n
  | _, .root, _, _ => Fin.elim0
  | _, .attach C site s, b, w =>
    let tail := reassemble C b (Fin.tail w)
    Fin.cons (invertRow s (spin b tail site) (w 0)) tail

theorem actual_parities (C : Cactus n) (b : Bool) (x : Pinned n) (i : Fin n) :
    oddSign (defectRows C b x i) = oddSign (signRows C i) := by
  induction C with
  | root => exact i.elim0
  | attach C site s ih => exact Fin.cases (row_parity s _ _) (fun j => ih _ j) i

theorem reassemble_actual (C : Cactus n) (b : Bool) (x : Pinned n) :
    reassemble C b (defectRows C b x)=x := by
  induction C with
  | root => exact Subsingleton.elim _ _
  | attach C site s ih => simp only [reassemble,defectRows,Fin.tail_cons,Fin.cons_zero,ih,row_left,Fin.cons_self_tail]

theorem actual_reassembled (C : Cactus n) (b : Bool) (w : Fin n → Signs)
    (h : ∀ i, oddSign (w i)=oddSign (signRows C i)) : defectRows C b (reassemble C b w)=w := by
  induction C with
  | root => exact Subsingleton.elim _ _
  | attach C site s ih =>
    have tail := ih (Fin.tail w) (fun i => h i.succ)
    have head : oddSign (w 0)=oddSign s := h 0
    simp only [reassemble,defectRows,Fin.tail_cons,Fin.cons_zero,tail]
    rw [row_right s _ (w 0) head,Fin.cons_self_tail]

/-- The n cycle-parity equations have disjoint rows. Every error table obeying them is realized
by exactly one spin configuration at a fixed root, including for an arbitrary attachment tree. -/
theorem realizable_iff (C : Cactus n) (b : Bool) (w : Fin n → Signs) :
    (∃! x, defectRows C b x = w) ↔ ∀ i, oddSign (w i)=oddSign (signRows C i) := by
  constructor
  · rintro ⟨x,h,_⟩ i
    rw [← h]; exact actual_parities C b x i
  · intro h
    refine ⟨reassemble C b w,actual_reassembled C b w h,?_⟩
    intro x hx
    rw [← hx,reassemble_actual]

/-- The two local fields per block, plus the free root, name every physical spin once. -/
def siteEquiv (n : ℕ) : (Bool × Pinned n) ≃ (Sites n → Bool) where
  toFun q := spin q.1 q.2
  invFun x := (x none, fun i => (x (some (i,false)),x (some (i,true))))
  left_inv q := by rcases q with ⟨b,x⟩; rfl
  right_inv x := by funext i; rcases i with _ | ⟨i,b⟩ <;> first | rfl | cases b <;> rfl

def freeEnergy (C : Cactus n) (q : Bool × Pinned n) := energy C q.1 q.2

theorem free_weight {R : Type*} [CommSemiring R] (C : Cactus n) (z : R) :
    weight (freeEnergy C) z = 2 * weight (energy C false) z := by
  change (∑ q : Bool × Pinned n, z ^ (energy C q.1 q.2)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change weight (energy C true) z + weight (energy C false) z = _
  rw [cactus_weight, cactus_weight]
  ring

private theorem triangle_floor : ∀ s : Signs, ∀ a : Bool, ∀ v : Pair,
    (if oddSign s then 1 else 0) ≤ triangle s a v := by decide

theorem energy_ge (C : Cactus n) (b : Bool) (x : Pinned n) : frustrated C ≤ energy C b x := by
  induction C with
  | root => rfl
  | attach C a s ih => exact Nat.add_le_add (ih _) (triangle_floor s _ _)

private theorem weight_factored {R : Type*} [CommSemiring R] (C : Cactus n) (b : Bool) (z : R) :
    weight (energy C b) z =
      ((1+3*z^2)^(n-frustrated C) * (3+z^2)^(frustrated C)) * z^(frustrated C) := by
  rw [cactus_weight, show 3*z+z^3=(3+z^2)*z by ring, mul_pow]; ring

theorem ground_count (C : Cactus n) (b : Bool) :
    multiplicity (energy C b) (frustrated C) = 3^(frustrated C) := by
  rw [← coefficient, weight_factored]
  rw [Polynomial.coeff_mul_X_pow', if_pos (le_refl _), Nat.sub_self]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp

theorem floor_attained (C : Cactus n) (b : Bool) : ∃ x, energy C b x = frustrated C := by
  have h : 0 < multiplicity (energy C b) (frustrated C) := by rw [ground_count]; positivity
  obtain ⟨x,hx⟩ := Fintype.card_pos_iff.mp h
  exact ⟨x,hx⟩

theorem free_ground (C : Cactus n) :
    multiplicity (freeEnergy C) (frustrated C) = 2*3^(frustrated C) := by
  rw [← coefficient, free_weight, two_mul, Polynomial.coeff_add, coefficient, ground_count, two_mul]

/-- Integer numerator of the half-fugacity partition, with common denominator 8 per triangle. -/
structure Summary where
  floor : ℕ
  degeneracy : ℕ
  numerator : ℕ
  deriving Repr, DecidableEq

def advance (odd : Bool) (v : Summary) : Summary :=
  if odd then ⟨v.floor+1,3*v.degeneracy,13*v.numerator⟩ else ⟨v.floor,v.degeneracy,14*v.numerator⟩

/-- The per-record charge covers one constructor inspection, three sign reads, two XORs, a branch,
up to three integer-word operations, and two record accesses. Multipliers are at most 14. -/
def solve : {n : ℕ} → Cactus n → Frontier.Meter Summary
  | _, .root => ⟨⟨0,1,1⟩,1⟩
  | _, .attach C _ s =>
    let prev := solve C
    ⟨advance (oddSign s) prev.value,prev.work+12⟩

theorem solve_value (C : Cactus n) :
    (solve C).value = ⟨frustrated C,3^(frustrated C),14^(n-frustrated C)*13^(frustrated C)⟩ := by
  induction C with
  | root => rfl
  | @attach m C a s ih =>
    simp only [solve,advance,ih,frustrated]
    cases h : oddSign s with
    | false =>
      have diff : m+1-frustrated C=m-frustrated C+1 := by have := frustrated_le C; omega
      simp [diff,pow_succ]; ring
    | true => simp [pow_succ]; constructor <;> ring

theorem solve_work (C : Cactus n) : (solve C).work = 1+12*n := by
  induction C with
  | root => rfl
  | attach C _ _ ih => simp only [solve, ih]; omega

theorem word_bound (C : Cactus n) :
    (solve C).value.numerator ≤ 2^(4*n) ∧ (solve C).value.degeneracy ≤ 2^(2*n) := by
  rw [solve_value]
  have hf := frustrated_le C
  change 14 ^ (n-frustrated C) * 13 ^ (frustrated C) ≤ 2^(4*n) ∧ 3 ^ (frustrated C) ≤ 2^(2*n)
  constructor
  · calc _ ≤ 16^(n-frustrated C) * 16^(frustrated C) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
         _ = 16^n := by rw [← pow_add, Nat.sub_add_cancel hf]
         _ = _ := by rw [pow_mul]; rfl
  · calc _ ≤ 4^(frustrated C) := Nat.pow_le_pow_left (by decide) _
         _ ≤ 4^n := Nat.pow_le_pow_right (by decide) hf
         _ = _ := by rw [pow_mul]; rfl

theorem half_partition (C : Cactus n) (b : Bool) :
    Gibbs.partition (energy C b) (1/2) = ((solve C).value.numerator : ℚ) / 8^n := by
  change weight _ _ = _
  rw [cactus_weight,solve_value]
  change (1+3*(1/2 : ℚ)^2)^(n-frustrated C)*(3*(1/2:ℚ)+(1/2:ℚ)^3)^(frustrated C) =
    ((14^(n-frustrated C)*13^(frustrated C) : ℕ) : ℚ) / 8^n
  push_cast
  rw [show (1+3*(1/2:ℚ)^2)=14/8 by norm_num, show (3*(1/2:ℚ)+(1/2:ℚ)^3)=13/8 by norm_num,
    div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.sub_add_cancel (frustrated_le C)]

def latest : (n : ℕ) → Sites n
  | 0 => none
  | _+1 => some (0,true)

/-- Successive triangles share only the last spin created by their predecessor. -/
def chain : (n : ℕ) → Cactus n
  | 0 => .root
  | n+1 => .attach (chain n) (latest n) (false,false,true)

@[simp] theorem frustrated_chain (n : ℕ) : frustrated (chain n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain,frustrated,oddSign,ih]

theorem chain_value (n : ℕ) : (solve (chain n)).value = ⟨n,3^n,13^n⟩ := by simp [solve_value]

example : (solve (chain 6)).value = ⟨6,729,4826809⟩ := by decide


/-! The following reader takes an arbitrarily ordered list of signed bonds. The physical labels
still identify each pair of newly introduced sites and their relative introduction order. Every
bond belongs to the youngest endpoint's block. The reader needs no attachment sites or sign
triples as input. The correctness hypothesis states which networks use this naming convention. -/

def siteRank : Sites n → ℕ
  | none => n
  | some (i,_) => i.val

def owner (e : Link (Sites n)) := min (siteRank e.1) (siteRank e.2.1)
def negativeAt (i : ℕ) (e : Link (Sites n)) := decide (owner e=i) && e.2.2

private theorem older_rank (a : Sites n) : siteRank (older a) = siteRank a+1 := by cases a <;> rfl

private theorem owner_raise (e : Link (Sites n)) : owner (raiseLink e) = owner e+1 := by
  simp [owner,raiseLink,older_rank,Nat.add_min_add_right]

/-- Scan raw bonds for the parity of one row. The charge includes accessing and comparing the
two endpoint ranks, comparing the result with the row index, reading the sign, and combining it. -/
def scan (i : ℕ) : List (Link (Sites n)) → Frontier.Meter Bool
  | [] => ⟨false,1⟩
  | e :: rest =>
    let r := scan i rest
    ⟨negativeAt i e ^^ r.value,r.work+8⟩

theorem scan_work (i : ℕ) (raw : List (Link (Sites n))) : (scan i raw).work = 1+8*raw.length := by
  induction raw with
  | nil => rfl
  | cons e rest ih => simp [scan,ih]; omega

private theorem scan_perm {raw alt : List (Link (Sites n))} (h : raw.Perm alt) (i : ℕ) :
    (scan i raw).value=(scan i alt).value := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [scan,ih]
  | swap => simp [scan,Bool.xor_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem old_zero (raw : List (Link (Sites n))) : (scan 0 (raw.map raiseLink)).value=false := by
  induction raw with
  | nil => rfl
  | cons e rest ih => simp [scan,negativeAt,owner_raise,ih]

private theorem old_succ (raw : List (Link (Sites n))) (i : ℕ) :
    (scan (i+1) (raw.map raiseLink)).value=(scan i raw).value := by
  induction raw with
  | nil => rfl
  | cons e rest ih => simp [scan,negativeAt,owner_raise,ih]; rfl

private theorem records_head (C : Cactus n) (a : Sites n) (s : Signs) :
    (scan 0 (records (.attach C a s))).value=oddSign s := by
  simp [records,scan,negativeAt,owner,siteRank,oddSign,old_zero,Bool.xor_assoc]

private theorem records_tail (C : Cactus n) (a : Sites n) (s : Signs) (i : ℕ) :
    (scan (i+1) (records (.attach C a s))).value=(scan i (records C)).value := by
  simp [records,scan,negativeAt,owner,siteRank,old_succ]

def readRows : (n : ℕ) → (Fin n → Frontier.Meter Bool) → Frontier.Meter Summary
  | 0, _ => ⟨⟨0,1,1⟩,1⟩
  | n+1, row =>
    let tail := readRows n (fun i => row i.succ)
    let bit := row 0
    ⟨advance bit.value tail.value,tail.work+bit.work+12⟩

private theorem rows_congr (f g : Fin n → Frontier.Meter Bool) (h : ∀ i,(f i).value=(g i).value) :
    (readRows n f).value=(readRows n g).value := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [readRows,h 0,ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

private theorem rows_work (f : Fin n → Frontier.Meter Bool) (w : ℕ) (h : ∀ i,(f i).work=w) :
    (readRows n f).work=1+n*(12+w) := by
  induction n with
  | zero => simp [readRows]
  | succ n ih =>
    simp only [readRows,h 0,ih (fun i => f i.succ) (fun i => h i.succ)]
    ring

def rawSolve (n : ℕ) (raw : List (Link (Sites n))) : Frontier.Meter Summary :=
  readRows n (fun i => scan i.val raw)

private theorem raw_records (C : Cactus n) : (rawSolve n (records C)).value=(solve C).value := by
  induction C with
  | root => rfl
  | @attach m C a s ih =>
    change advance (scan 0 (records (.attach C a s))).value
      (readRows m (fun i => scan (i.val+1) (records (.attach C a s)))).value =
        advance (oddSign s) (solve C).value
    rw [records_head, rows_congr _ (fun i => scan i.val (records C)) (fun i => records_tail C a s i.val)]
    exact congrArg _ ih

/-- No decomposition argument is evaluated by the raw solver. The promise permits any ordering
of the bond records and any choice of old attachment vertex at every block. -/
theorem raw_correct (raw : List (Link (Sites n))) (C : Cactus n) (h : raw.Perm (records C)) :
    (rawSolve n raw).value=(solve C).value :=
  (rows_congr _ _ (fun i => scan_perm h i.val)).trans (raw_records C)

theorem raw_work (n : ℕ) (raw : List (Link (Sites n))) :
    (rawSolve n raw).work=1+n*(13+8*raw.length) := by
  unfold rawSolve
  rw [rows_work _ (1+8*raw.length) (fun i => scan_work i.val raw)]
  ring

theorem raw_energy (C : Cactus n) (raw : List (Link (Sites n))) (h : raw.Perm (records C))
    (b : Bool) (x : Pinned n) : (raw.map (fun e => (asBond e).cost (spin b x))).sum=energy C b x :=
  (h.map _).sum_eq.trans (record_energy C b x)

/-- A supplied block decomposition can be checked against the input's multiplicities and endpoints. -/
def accepts (C : Cactus n) (raw : List (Link (Sites n))) := decide (raw.Perm (records C))

theorem accepts_iff (C : Cactus n) (raw : List (Link (Sites n))) :
    accepts C raw = true ↔ raw.Perm (records C) := by simp [accepts]

example : (rawSolve 4 (records (chain 4)).reverse).value = ⟨4,81,28561⟩ := by decide

end PhysicalPnp.IsingArticulation
