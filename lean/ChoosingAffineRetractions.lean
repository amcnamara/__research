/-!
The maps below model translations of a binary affine space. A true bit means
the point must move. The point predicate is arbitrary, with no cardinality
or degree premise.
-/
namespace ChoosingAffineRetractions

variable {P : Type}

def select (move : P → P) (h : P → Bool) (x : P) : P :=
  if h x then move x else x

/-- Exchange two commuting moves when both cross derivatives are one. -/
theorem exchange {P : Type} (Y : P → Prop)
    (off move : P → P) (flag h : P → Bool)
    (clear : ∀ x, Y x → flag x = true → Y (off x))
    (fold : ∀ x, Y x → h x = true → Y (move x))
    (off2 : ∀ x, off (off x) = x)
    (comm : ∀ x, off (move x) = move (off x))
    (off_h : ∀ x, h (off x) = !h x)
    (off_flag : ∀ x, flag (off x) = !flag x)
    (move_flag : ∀ x, flag (move x) = !flag x) :
    ∀ x, Y x → flag x = true → Y (move x) := by
  intro x hx one
  cases e : h x with
  | true => exact fold x hx e
  | false =>
    have a := clear x hx one
    have b := fold (off x) a (by rw [off_h, e]; rfl)
    have c := clear (move (off x)) b (by rw [move_flag, off_flag, one]; rfl)
    rw [comm, off2] at c
    exact c

/-- Restricting along one translation identifies the two zero slices.
The inverse uses the same translation and a different test bit. -/
theorem slice {Y : P → Prop} {v : P → P} {g h : P → Bool}
    (iv : ∀ x, v (v x) = x)
    (gv : ∀ x, g (v x) = !g x)
    (hv : ∀ x, h (v x) = !h x)
    (fold : ∀ x, Y x → h x = true → Y (v x))
    {x : P} (hx : Y x) (gx : g x = false) :
    Y (select v h x) ∧ h (select v h x) = false ∧
    select v g (select v h x) = x := by
  cases e : h x with
  | false =>
    have a : select v h x = x := if_neg (by rw [e]; decide)
    rw [a]
    exact ⟨hx, e, if_neg (by rw [gx]; decide)⟩
  | true =>
    have a : select v h x = v x := if_pos e
    rw [a]
    refine ⟨fold x hx e, ?_, ?_⟩
    · rw [hv, e]; rfl
    · have t : g (v x) = true := by rw [gv, gx]; rfl
      unfold select
      rw [if_pos t, iv]

/-- One vanishing cross derivative gives a common second slice.
On g = false, first move u and then conditionally v. -/
theorem project {Y : P → Prop} {u v : P → P} {g h : P → Bool} {b : Bool}
    (hu : ∀ x, h (u x) = !h x) (hv : ∀ x, h (v x) = h x)
    (gu : ∀ x, g (u x) = (g x ^^ b)) (gv : ∀ x, g (v x) = !g x)
    (a : ∀ x, Y x → h x = true → Y (u x))
    (c : ∀ x, Y x → g x = true → Y (v x))
    {x : P} (hx : Y x) (gx : g x = false) (one : h x = true) :
    let z := if b then v (u x) else u x
    Y z ∧ g z = false ∧ h z = false := by
  have p := a x hx one
  cases b with
  | false =>
    change Y (u x) ∧ g (u x) = false ∧ h (u x) = false
    exact ⟨p, by rw [gu, gx]; rfl, by rw [hu, one]; rfl⟩
  | true =>
    change Y (v (u x)) ∧ g (v (u x)) = false ∧ h (v (u x)) = false
    have q : g (u x) = true := by rw [gu, gx]; rfl
    exact ⟨c _ p q, by rw [gv, q]; rfl, by rw [hv, hu, one]; rfl⟩

#print axioms exchange
#print axioms slice
#print axioms project

end ChoosingAffineRetractions
