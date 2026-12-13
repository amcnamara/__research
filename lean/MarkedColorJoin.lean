import Std

/-!
Joint color parity with labelled completions on both sides. The marker is part
of the key. The assignment lists may repeat entries. The two *key* lists only
have to cover the used keys without duplication, so empty fibers are allowed.
-/

namespace MarkedColorJoin

abbrev Key := Bool × List Nat

/-- On a full cut every shared row has target 1. For an internal join,
put 1 at the closing rows and the desired occupancy on the remaining rows. -/
def accepts (marker : Bool) (target : List Nat) (a b : Key) : Bool :=
  ((a.1 || b.1) == marker) && (a.2.length == target.length) &&
    (b.2.length == target.length) && (List.zipWith (· + ·) a.2 b.2 == target)

def mass (xs : List α) (f : α → Nat) := (xs.map f).sum

def fiber (xs : List α) (w : α → Nat) (key : α → Key) (k : Key) :=
  mass xs fun x => if key x = k then w x else 0

private theorem linear (xs : List α) (f g : α → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    omega

private theorem single (ks : List Key) (k : Key) (w : Nat) (f : Key → Nat)
    (unique : ks.Nodup) :
    mass ks (fun j => (if k = j then w else 0) * f j) =
    if k ∈ ks then w * f k else 0 := by
  induction ks with
  | nil => simp [mass]
  | cons a ks ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    change (if k = a then w else 0) * f a + mass ks _ = _
    rw [ih tail]
    by_cases h : k = a
    · subst k
      simp [absent]
    · simp [h]

/-- Sum once for each occupied key. Distinct assignments in its fiber add. -/
theorem grouped (xs : List α) (w : α → Nat) (key : α → Key) (ks : List Key)
    (unique : ks.Nodup) (covered : ∀ x ∈ xs, key x ∈ ks) (f : Key → Nat) :
    mass ks (fun k => fiber xs w key k * f k) = mass xs (fun x => w x * f (key x)) := by
  induction xs with
  | nil =>
    have : ∀ ts : List Key, mass ts (fun _ => 0) = 0 := by
      intro ts
      induction ts <;> simp_all [mass]
    simpa only [fiber, mass, List.map_nil, List.sum_nil, Nat.zero_mul] using this ks
  | cons x xs ih =>
    have h := single ks (key x) (w x) f unique
    rw [if_pos (covered x List.mem_cons_self)] at h
    change mass ks (fun k => ((if key x = k then w x else 0) + fiber xs w key k) * f k)
      = w x * f (key x) + mass xs _
    simp only [Nat.add_mul]
    rw [linear, h, ih (fun a ha => covered a (List.mem_cons_of_mem x ha))]

/-- Marked gluing. The left side is the table update; on the right every
actual pair contributes its product weight once exactly when it passes. -/
theorem join (xs : List α) (ys : List β) (w : α → Nat) (v : β → Nat)
    (left : α → Key) (right : β → Key) (ks ts : List Key)
    (uk : ks.Nodup) (ut : ts.Nodup) (ck : ∀ x ∈ xs, left x ∈ ks)
    (ct : ∀ y ∈ ys, right y ∈ ts) (marker : Bool) (target : List Nat) :
    mass ks (fun k => fiber xs w left k *
      mass ts (fun t => fiber ys v right t * (accepts marker target k t).toNat)) =
    mass xs (fun x => w x *
      mass ys (fun y => v y * (accepts marker target (left x) (right y)).toNat)) := by
  rw [grouped xs w left ks uk ck]
  simp only [grouped ys v right ts ut ct]

end MarkedColorJoin
