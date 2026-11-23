import PhysicalPnp.IsingSyndromeVerifier
import Mathlib.Algebra.Polynomial.BigOperators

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

def records : {n : ℕ} → Cactus n → List (Link (Sites n))
  | _, .root => []
  | _, .attach C site s =>
    let a := older site
    let u := some (0,false)
    let v := some (0,true)
    [(a,u,s.1),(u,v,s.2.1),(v,a,s.2.2)] ++
      (records C).map (fun e => (older e.1, older e.2.1, e.2.2))

theorem record_energy (C : Cactus n) (b : Bool) (x : Pinned n) :
    ((records C).map (fun e => (asBond e).cost (spin b x))).sum = energy C b x := by
  induction C with
  | root => rfl
  | attach C a s ih =>
    have old (i) : spin b x (older i) = spin b (Fin.tail x) i := by cases i <;> rfl
    simp only [records, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, physical_bond, old]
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

end PhysicalPnp.IsingArticulation
