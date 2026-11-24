import PhysicalPnp.Machine
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! A ceiling on binary information lower bounds obtained from a single
fooling family at each spatial cut of a raw n-bit input. Each half must
individually distinguish every label. The statement bounds this proof
method's summed information demand, independently of the target language. -/
namespace PhysicalPnp.FixedSearch.CutLimit

abbrev Bits (n : ℕ) := Fin n → Bool

structure Family (test : Bits a → Bits b → Bool) (k : ℕ) where
  left : Bits k → Bits a
  right : Bits k → Bits b
  answer : Bool
  same : ∀ w, test (left w) (right w) = answer
  mixed : ∀ v w, v ≠ w →
    test (left v) (right w) ≠ answer ∨ test (left w) (right v) ≠ answer

private theorem bit_count {m n : ℕ} (f : Bits m → Bits n) (injective : Function.Injective f) : m ≤ n := by
  have h := Fintype.card_le_of_injective f injective
  simpa only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.pow_le_pow_iff_right (by decide : 1<2)] using h

theorem each_half {test : Bits a → Bits b → Bool} (F : Family test k) : k ≤ min a b := by
  apply Nat.le_min.mpr
  constructor
  · apply bit_count (n:=a) F.left
    intro u v eq
    by_contra different
    exact (F.mixed u v different).elim (fun bad => bad (by rw [eq]; exact F.same v))
      (fun bad => bad (by rw [←eq]; exact F.same u))
  · apply bit_count (n:=b) F.right
    intro u v eq
    by_contra different
    exact (F.mixed u v different).elim (fun bad => bad (by rw [←eq]; exact F.same u))
      (fun bad => bad (by rw [eq]; exact F.same v))

private def widen (w : Bits m) (i : Fin a) := if h : i.val<m then w ⟨i.val,h⟩ else false
private def narrow (h : m≤a) (w : Bits a) : Bits m := fun i => w (i.castLE h)

private theorem decode (h : m≤a) (w : Bits m) : narrow h (widen w) = w := by
  funext i
  simp [narrow,widen,i.isLt]

/-- Each individual cut's capacity is attained by comparing the first
min(a,b) bits on its two sides. -/
def attaining (a b : ℕ) : Family (fun l r => decide (narrow (Nat.min_le_left a b) l =
    narrow (Nat.min_le_right a b) r)) (min a b) where
  left := widen
  right := widen
  answer := true
  same := fun _ => by simp [decode]
  mixed := fun v w ne => Or.inl (by simp [decode,ne])

def capacity (n : ℕ) := ∑ c ∈ Finset.range (n+1), min c (n-c)

private theorem recurrence (n : ℕ) : capacity (n+2) = capacity n + (n+1) := by
  unfold capacity
  rw [Finset.sum_range_succ _ (n+2), Finset.sum_range_succ' _ (n+1)]
  simp only [Nat.sub_self,Nat.min_zero,Nat.zero_min,add_zero]
  have interior (c : ℕ) (mem : c ∈ Finset.range (n+1)) :
      min (c+1) (n+2-(c+1)) = min c (n-c) + 1 := by
    have := Finset.mem_range.mp mem
    omega
  rw [Finset.sum_congr rfl interior,Finset.sum_add_distrib]
  simp

theorem capacity_exact (n : ℕ) : capacity n = (n/2)*((n+1)/2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [recurrence,ih,show (n+2)/2=n/2+1 by omega,show (n+2+1)/2=(n+1)/2+1 by omega]
    have halves : n/2+(n+1)/2=n := by omega
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

/-- Even if a different family and answer polarity are used at every cut,
the total number of independent label bits certified this way is bounded
by floor(n/2)*ceil(n/2). This does not impose an upper bound on running time. -/
theorem raw_cut_ceiling (L : Language) (n : ℕ) (bits : ℕ → ℕ)
    (charts : ∀ c ≤ n, Nonempty (Family (a:=c) (b:=n-c)
      (fun l r => L (List.ofFn l ++ List.ofFn r)) (bits c))) :
    ∑ c ∈ Finset.range (n+1), bits c ≤ (n/2)*((n+1)/2) := by
  rw [←capacity_exact]
  apply Finset.sum_le_sum
  intro c mem
  have within := Finset.mem_range.mp mem
  exact (charts c (by omega)).elim each_half

end PhysicalPnp.FixedSearch.CutLimit
