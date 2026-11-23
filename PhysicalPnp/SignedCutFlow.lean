import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Integral flows on finite numbered unit-capacity records. Parallel, reverse and
self-loop records have independent bits. Conservation is expressed across every cut. -/

namespace PhysicalPnp.SignedCutFlow

structure Digraph (n m : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n

abbrev Flow (m : ℕ) := Vector Bool m
abbrev Side (n : ℕ) := Fin n → Bool

def read (a : Vector A k) (i : Fin k) : A := a[i.val]

@[simp] theorem read_ofFn (f : Fin k → A) (i : Fin k) : read (Vector.ofFn f) i = f i := by
  simp [read]

def cross (a b : Bool) : ℕ := if a && !b then 1 else 0

def cap (G : Digraph n m) (q : Side n) : ℕ := ∑ e, cross (q (G.tail e)) (q (G.head e))

def bit (a : Bool) : ℤ := if a then 1 else 0

def jump (q : Side n) (u v : Fin n) : ℤ := bit (q u) - bit (q v)

def transfer (G : Digraph n m) (f : Flow m) (q : Side n) (e : Fin m) : ℤ :=
  if read f e then jump q (G.tail e) (G.head e) else 0

def net (G : Digraph n m) (f : Flow m) (q : Side n) : ℤ := ∑ e, transfer G f q e

def Valid (G : Digraph n m) (f : Flow m) (s t : Fin n) (value : ℕ) : Prop :=
  ∀ q, net G f q = (value : ℤ) * jump q s t

/-- At a vertex, outgoing units minus incoming units. Self-loops cancel. -/
def balance (G : Digraph n m) (f : Flow m) (v : Fin n) : ℤ :=
  (∑ e, if G.tail e = v ∧ read f e = true then 1 else 0) -
    ∑ e, if G.head e = v ∧ read f e = true then 1 else 0

theorem conservation (G : Digraph n m) (f : Flow m) {s t : Fin n} {z : ℕ}
    (valid : Valid G f s t z) (v : Fin n) : balance G f v =
      (if s=v then (z : ℤ) else 0) - (if t=v then (z : ℤ) else 0) := by
  let q : Side n := fun i => decide (i=v)
  have singleton : balance G f v = net G f q := by
    unfold balance net
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases h : read f e <;> by_cases a : G.tail e = v <;> by_cases b : G.head e = v <;>
      simp [q, transfer, jump, bit, a, b, h]
  rw [singleton, valid q]
  by_cases a : s=v <;> by_cases b : t=v <;> simp [q, jump, bit, a, b]

def empty (m : ℕ) : Flow m := Vector.replicate m false

theorem valid_empty (G : Digraph n m) (s t : Fin n) : Valid G (empty m) s t 0 := by
  intro q
  simp [net, transfer, empty, read]

def residualTail (G : Digraph n m) (f : Flow m) (e : Fin m) :=
  if read f e then G.head e else G.tail e

def residualHead (G : Digraph n m) (f : Flow m) (e : Fin m) :=
  if read f e then G.tail e else G.head e

def Closed (G : Digraph n m) (f : Flow m) (q : Side n) : Prop :=
  ∀ e, q (residualTail G f e) = true → q (residualHead G f e) = true

theorem net_le_cap (G : Digraph n m) (f : Flow m) (q : Side n) : net G f q ≤ (cap G q : ℤ) := by
  unfold net cap
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro e _
  cases h : read f e <;> cases hu : q (G.tail e) <;> cases hv : q (G.head e) <;>
    norm_num [transfer, jump, bit, cross, h, hu, hv]

theorem saturated (G : Digraph n m) (f : Flow m) (q : Side n) (closed : Closed G f q) :
    net G f q = (cap G q : ℤ) := by
  unfold net cap
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  have h := closed e
  cases used : read f e <;> cases hu : q (G.tail e) <;> cases hv : q (G.head e) <;>
    simp_all [transfer, jump, bit, cross, residualTail, residualHead]

theorem cap_le (G : Digraph n m) (q : Side n) : cap G q ≤ m := by
  calc
    cap G q ≤ ∑ _e : Fin m, 1 := Finset.sum_le_sum fun e _ => by
      unfold cross
      split <;> decide
    _ = m := by simp

theorem value_le (G : Digraph n m) (f : Flow m) (s t : Fin n) {value : ℕ}
    (valid : Valid G f s t value) (q : Side n) (hs : q s = true) (ht : q t = false) :
    value ≤ cap G q := by
  have bound := net_le_cap G f q
  rw [valid q] at bound
  simpa [jump, bit, hs, ht] using bound

theorem value_le_records (G : Digraph n m) (f : Flow m) {s t : Fin n} {value : ℕ}
    (ne : s ≠ t) (valid : Valid G f s t value) : value ≤ m := by
  let q : Side n := fun i => decide (i = s)
  exact (value_le G f s t valid q (by simp [q]) (by simp [q, ne.symm])).trans (cap_le G q)

/-- Rebuild a materialized vector once per augmentation. A predecessor path
is stored in reverse order; only membership matters for these unit updates. -/
def augment (f : Flow m) (path : List (Fin m)) : Flow m :=
  Vector.ofFn fun e => if e ∈ path then !(read f e) else read f e

@[simp] theorem augment_nil (f : Flow m) : augment f [] = f := by
  ext i hi
  simp [augment, read]

theorem net_cons (G : Digraph n m) (f : Flow m) (e : Fin m) (p : List (Fin m))
    (fresh : e ∉ p) (q : Side n) : net G (augment f (e::p)) q =
      net G (augment f p) q + jump q (residualTail G f e) (residualHead G f e) := by
  have term (i : Fin m) : transfer G (augment f (e::p)) q i - transfer G (augment f p) q i =
      if i=e then jump q (residualTail G f e) (residualHead G f e) else 0 := by
    by_cases eq : i=e
    · subst i
      cases used : read f e <;> simp [transfer, augment, residualTail, residualHead, fresh, used, jump]
    · simp [transfer, augment, eq]
  have diff : net G (augment f (e::p)) q - net G (augment f p) q =
      jump q (residualTail G f e) (residualHead G f e) := by
    unfold net
    rw [← Finset.sum_sub_distrib]
    simp_rw [term]
    simp
  omega

def PathValue (G : Digraph n m) (f : Flow m) (s v : Fin n) (p : List (Fin m)) : Prop :=
  ∀ q, net G (augment f p) q = net G f q + jump q s v

theorem path_start (G : Digraph n m) (f : Flow m) (s : Fin n) : PathValue G f s s [] := by
  intro q
  simp [jump]

theorem path_extend (G : Digraph n m) (f : Flow m) (s : Fin n) (e : Fin m) (p : List (Fin m))
    (fresh : e ∉ p) (prev : PathValue G f s (residualTail G f e) p) :
    PathValue G f s (residualHead G f e) (e::p) := by
  intro q
  rw [net_cons _ _ _ _ fresh, prev]
  unfold jump
  omega

theorem valid_augment (G : Digraph n m) (f : Flow m) {s t : Fin n} {value : ℕ}
    (valid : Valid G f s t value) {p : List (Fin m)} (path : PathValue G f s t p) :
    Valid G (augment f p) s t (value+1) := by
  intro q
  rw [path q, valid q]
  push_cast
  ring

end PhysicalPnp.SignedCutFlow
