import CountingTablesAfterFixingEveryDataWire
import Mathlib.Logic.Relation

/-!
Finite budget calculation for the three wiring cases of a signed circuit.
"e" bounds each listed error and is uniform over every residual problem.
The combinatorial assertions producing the runs and terminal records are
hypotheses. No hypothesis is summed once for each gate elimination.
-/

namespace CompactFusion.Protected

open Relation

/-- The original test-only estimate is available at every stage. -/
structure Stage (e : ℕ) where
  m : ℕ
  s : ℕ
  floor : 3 * m ≤ s + e

variable {e : ℕ}

def left (a : Stage e) := a.s + e - 3 * a.m

theorem balance (a : Stage e) : left a + 3 * a.m = a.s + e :=
  Nat.sub_add_cancel a.floor

/-- The marked labels have disjoint pairs of raw gates. -/
structure State (e : ℕ) where
  stage : Stage e
  marked : ℕ

def Step (x y : State e) : Prop :=
  ∃ z : ℕ, y.stage.m + 1 = x.stage.m ∧ y.stage.s + z = x.stage.s ∧
    ((z = 3 ∧ x.marked ≤ y.marked) ∨ (4 ≤ z ∧ x.marked ≤ y.marked + z))

theorem paid {x y : State e} (h : ReflTransGen Step x y) :
    left y.stage ≤ left x.stage ∧
    x.marked + 4 * left y.stage ≤ y.marked + 4 * left x.stage := by
  induction h with
  | refl => omega
  | @tail a b _ step _ =>
    obtain ⟨z,hm,hs,h⟩ := step
    have := balance a.stage
    have := balance b.stage
    omega

/-- The initial and terminal differences between raw counts and the
regular disjoint pairs are both covered by the common error allowance. -/
def Arrival (a b : Stage e) (original final : ℕ) : Prop :=
  ∃ p q, original ≤ p + e ∧ q ≤ final + e ∧
    ReflTransGen Step (⟨a,p⟩ : State e) ⟨b,q⟩

theorem transport {a b : Stage e} {original final k extra : ℕ}
    (h : Arrival a b original final)
    (hk : 4 ≤ k) (cost : final ≤ k * left b + extra) :
    original ≤ k * left a + extra + 2 * e := by
  obtain ⟨p,q,hp,hq,r⟩ := h
  obtain ⟨fall, pay⟩ := paid r
  change left b ≤ left a at fall
  change p + 4 * left b ≤ q + 4 * left a at pay
  have := Nat.mul_le_mul_left (k - 4) fall
  rw [Nat.sub_mul, Nat.sub_mul] at this
  have := Nat.mul_le_mul_right (left b) hk
  have := Nat.mul_le_mul_right (left a) hk
  omega

/-- Mixed pairs. Slots not occupied by marks, positive slack, and
private disjunctions with a second positive mark are separately charged. -/
def Mixed (a : Stage e) (g : ℕ) : Prop :=
  ∃ U S Q V P : ℕ,
    U + S ≤ 4 * left a + e ∧
    Q ≤ left a + e ∧
    P ≤ U + Q + e ∧
    V ≤ P + S + Q + e ∧
    g ≤ 2 * V + e

theorem mixed {a : Stage e} {g : ℕ} (h : Mixed a g) :
    g ≤ 12 * left a + 13 * e := by
  obtain ⟨U,S,Q,V,P,h⟩ := h
  omega

def MixedRun (a : Stage e) (count : ℕ) : Prop :=
  ∃ b g, Arrival a b count g ∧ Mixed b g

theorem mixed_price {a : Stage e} {count : ℕ} (run : MixedRun a count) :
    count ≤ 12 * left a + 15 * e := by
  obtain ⟨b,g,h,k⟩ := run
  have := transport h (by decide : 4 ≤ 12) (mixed k)
  omega

/-- The mixed labels still present at this endpoint can be charged by a
separate run starting *here*. Holding them at one removes two gates each.
A common consumer of two positive ORs is counted once as a start. -/
def BothOr (a : Stage e) (g : ℕ) : Prop :=
  ∃ l h extra exits paths : ℕ,
    MixedRun a l ∧
    h ≤ left a + e ∧
    extra ≤ left a + l + h + e ∧
    exits ≤ 2 * extra + 1 ∧
    g ≤ h + paths + 2 * exits ∧
    paths ≤ left a + l + e

theorem both_or {a : Stage e} {g : ℕ} (h : BothOr a g) :
    g ≤ 70 * left a + (85 * e + 2) := by
  obtain ⟨l,k,d,q,i,run,h⟩ := h
  have := mixed_price run
  omega

def OrRun (a : Stage e) (count : ℕ) : Prop :=
  ∃ b g, Arrival a b count g ∧ BothOr b g

theorem or_price {a : Stage e} {count : ℕ} (run : OrRun a count) :
    count ≤ 70 * left a + 87 * e + 2 := by
  obtain ⟨b,g,h,k⟩ := run
  have := transport h (by decide : 4 ≤ 70) (both_or k)
  omega

/-- Of the remaining core gates r are forced, t are ORs with exactly
one forced input, b see no forced input. The last inequality bounds
the number of successful paths using the restoration and exit slots. -/
def BothAnd (a : Stage e) (g : ℕ) : Prop :=
  ∃ l r t b sigma rho q good fail : ℕ,
    MixedRun a l ∧
    r + t + b ≤ g + left a + l + e ∧
    g + r + rho + sigma ≤ 2 * r + t + e ∧
    q ≤ 2 * b + 1 ∧
    good + fail = g ∧ fail ≤ q ∧ good ≤ t ∧
    good ≤ (t - good) + (r + rho) + rho + sigma + (q - fail) + e

theorem both_and {a : Stage e} {g : ℕ} (h : BothAnd a g) :
    g ≤ 52 * left a + (68 * e + 2) := by
  obtain ⟨l,r,t,b,u,v,q,z,f,run,h⟩ := h
  have := mixed_price run
  omega

def AndRun (a : Stage e) (count : ℕ) : Prop :=
  ∃ b g, Arrival a b count g ∧ BothAnd b g

theorem and_price {a : Stage e} {count : ℕ} (run : AndRun a count) :
    count ≤ 52 * left a + 70 * e + 2 := by
  obtain ⟨b,g,h,k⟩ := run
  have := transport h (by decide : 4 ≤ 52) (both_and k)
  omega

/-- Each two-use label reduces the baseline of three raw slots by one. -/
def Slots (a : Stage e) (p : ℕ) : Prop :=
  ∃ i j k, MixedRun a i ∧ OrRun a j ∧ AndRun a k ∧
    3 * a.m ≤ p + i + j + k + e

theorem used {a : Stage e} {p : ℕ} (slots : Slots a p) :
    a.s ≤ p + 135 * left a + 173 * e + 4 := by
  obtain ⟨i,j,k,hi,hj,hk,hw⟩ := slots
  have := mixed_price hi
  have := or_price hj
  have := and_price hk
  have := balance a
  omega

/-- No logarithm rounding. The inequality 3^5 ≤ 2^8 suffices. -/
theorem compare {m w c : ℕ} (covered : m ≤ 8 * w)
    (tables : 2 ^ w ≤ 3 ^ (2 * c + 1)) : 5 * m ≤ 128 * c + 64 := by
  have h : 2 ^ (5 * w) ≤ 2 ^ (8 * (2 * c + 1)) := by
    rw [Nat.mul_comm 5, pow_mul, pow_mul]
    have h₁ := Nat.pow_le_pow_left tables 5
    have h₂ := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) (2 * c + 1)
    rw [← pow_mul 3, Nat.mul_comm (2 * c + 1) 5, pow_mul 3] at h₁
    exact h₁.trans h₂
  have := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp h
  omega

/-- The initial stage need not already be reduced. Every initial removal
costs at least four gates per label, so it pays the higher coefficient. -/
theorem coefficient {a warm : Stage e} {p w : ℕ}
    (initial : a.m ≤ warm.m) (paid4 : a.s + 4 * (warm.m - a.m) ≤ warm.s)
    (slots : Slots a p) (covered : a.m ≤ 8 * w)
    (tables : 2 ^ w ≤ 3 ^ (2 * (a.s - p) + 1)) :
    10369 * warm.m ≤ 3456 * warm.s + 7900 * e + 116 := by
  have := compare covered tables
  have := used slots
  have := balance a
  omega

open DataWires Fintype
open scoped Classical

theorem from_dag {I X Y W : Type*} [Fintype I] [Fintype W]
    {D : DAG I (X × Y)} (S : Split D)
    (live : ∀ g : DataGate S, ∃ w : Wire D, atWire w = g.val.val)
    (y : Y) (out : I) (rows : W → X)
    (separate : Function.Injective fun w z => D.val out (rows w, z))
    {a warm : Stage e} (initial : a.m ≤ warm.m)
    (paid4 : a.s + 4 * (warm.m - a.m) ≤ warm.s)
    (size : a.s = card (Gate D))
    (slots : Slots a (card (DataLiteral S)))
    {w : ℕ} (covered : a.m ≤ 8 * w) (distinct : 2 ^ w ≤ card W) :
    10369 * warm.m ≤ 3456 * warm.s + 7900 * e + 116 := by
  apply coefficient initial paid4 slots covered
  rw [size]
  exact distinct.trans (DataWires.count S live y out rows separate)

#print axioms paid
#print axioms from_dag

end CompactFusion.Protected
