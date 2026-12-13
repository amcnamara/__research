import Std

namespace HammingOrderCompression

/-- Counts are common ones, first only, second only, and neither. -/
theorem curvature (a b c n : Nat) :
    (c+a)*(b+n) + (c+b)*(a+n) =
      c*(a+b+n) + (c+a+b)*n + a*b + a*b := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm b a]
  omega

theorem repair (a b c n : Nat) (ha : 0 < a) (hb : 0 < b)
    (x y lo hi : Int) (err : lo + hi ≤ x + y + 2) :
    lo + ↑(c*(a+b+n)) + (hi + ↑((c+a+b)*n)) ≤
      x + ↑((c+a)*(b+n)) + (y + ↑((c+b)*(a+n))) := by
  have h := curvature a b c n
  have hpos := Nat.mul_pos ha hb
  omega

variable {α : Type}
abbrev Word (α : Type) := α → Bool
def low (x y : Word α) : Word α := fun i => x i && y i
def high (x y : Word α) : Word α := fun i => x i || y i
def Submod (f : Word α → Int) :=
  ∀ x y, f (low x y) + f (high x y) ≤ f x + f y

/-- g is increasing on the closed sets after adding the large cardinality
term. The price left to subtract is modular. -/
theorem close_extension (cl : Word α → Word α) (g m : Word α → Int)
    (closed : ∀ x y, g (low (cl x) (cl y)) + g (high (cl x) (cl y)) ≤ g (cl x) + g (cl y))
    (weaken : ∀ x y, g (cl (low x y)) ≤ g (low (cl x) (cl y)))
    (unionEq : ∀ x y, cl (high x y) = high (cl x) (cl y))
    (modular : ∀ x y, m (low x y) + m (high x y) = m x + m y) :
    Submod (fun x => g (cl x) - m x) := by
  intro x y
  dsimp only
  rw [unionEq]
  have hc := closed x y
  have hw := weaken x y
  have hm := modular x y
  omega

def diff (x y : Bool) : Int := if x == y then 0 else 1

theorem one_bit (x y u v : Bool) :
    diff (x && y) (u && v) + diff (x || y) (u || v) ≤ diff x u + diff y v := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide

def distance (cols : List α) (x y : Word α) : Int :=
  (cols.map (fun i => diff (x i) (y i))).sum

theorem joint_distance (cols : List α) (x y u v : Word α) :
    distance cols (low x y) (low u v) + distance cols (high x y) (high u v) ≤
    distance cols x u + distance cols y v := by
  induction cols with
  | nil => exact Int.le_refl _
  | cons i tail ih =>
    have h := one_bit (x i) (y i) (u i) (v i)
    simp only [distance, low, high, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- g is the partial minimum along a positive multiple of Hamming distance.
No assumption that the minimizer is unique. -/
theorem envelope (cols : List α) (f g : Word α → Int) (L : Int) (positive : 0 ≤ L)
    (sub : Submod f) (bound : ∀ x y, g x ≤ f y + L*distance cols x y)
    (attain : ∀ x, ∃ y, g x = f y + L*distance cols x y) : Submod g := by
  intro x y
  obtain ⟨u, hx⟩ := attain x
  obtain ⟨v, hy⟩ := attain y
  have h₁ := bound (low x y) (low u v)
  have h₂ := bound (high x y) (high u v)
  have hsub := sub u v
  have h := Int.mul_le_mul_of_nonneg_left (joint_distance cols x y u v) positive
  rw [Int.mul_add, Int.mul_add] at h
  omega

/-- Clear denominators in the leakage bound for all centres of the envelope. -/
theorem leakage_aux (a b n : Nat) :
    (a+b)^n * (a-n*b) ≤ a^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : (a+b)*(a-(n+1)*b) ≤ a*(a-n*b) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      rw [Nat.mul_comm b a]
      omega
    calc
      _ = (a+b)^n * ((a+b)*(a-(n+1)*b)) := by rw [Nat.pow_succ (a+b) n, Nat.mul_assoc]
      _ ≤ (a+b)^n * (a*(a-n*b)) := Nat.mul_le_mul_left _ step
      _ = ((a+b)^n * (a-n*b)) * a := by rw [Nat.mul_comm a (a-n*b), Nat.mul_assoc]
      _ ≤ a^(n+1) * a := Nat.mul_le_mul_right a ih
      _ = _ := by rw [Nat.pow_succ a (n+1)]

theorem leakage (a b n : Nat) (positive : 0 < a) (small : 16*(n*b) ≤ a) :
    15*(a+b)^n ≤ 16*a^n := by
  have h : 15*a ≤ 16*(a-n*b) := by omega
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    _ = (a+b)^n * (15*a) := by rw [Nat.mul_comm 15, Nat.mul_assoc]
    _ ≤ (a+b)^n * (16*(a-n*b)) := Nat.mul_le_mul_left _ h
    _ = 16*((a+b)^n * (a-n*b)) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 16, Nat.mul_assoc]
    _ ≤ 16*a^(n+1) := Nat.mul_le_mul_left 16 (leakage_aux a b n)
    _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

#print axioms curvature
#print axioms leakage
#print axioms repair
#print axioms close_extension
#print axioms one_bit
#print axioms joint_distance
#print axioms envelope
end HammingOrderCompression
