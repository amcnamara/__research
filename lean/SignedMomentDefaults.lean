/- A visibility word says which tokens use their joint low-order law.
   A false position uses a fixed default. Functions are integer-valued
   expectations before reduction modulo a prime. -/
namespace SignedMomentDefaults

abbrev Statistic := List Bool → Int

def weight : List Bool → Nat
  | [] => 0
  | false :: xs => weight xs
  | true :: xs => weight xs + 1

def depends : List Bool → Statistic → Prop
  | [], _ => True
  | m :: ms, f =>
    depends ms (fun x => f (false :: x)) ∧
    depends ms (fun x => f (true :: x)) ∧
    (m = false → ∀ x, f (true :: x) = f (false :: x))

def estimate : Nat → Nat → Statistic → Int
  | 0, _, f => f []
  | n+1, 0, f => estimate n 0 (fun x => f (false :: x))
  | n+1, h+1, f =>
    estimate n (h+1) (fun x => f (false :: x)) +
    (estimate n h (fun x => f (true :: x)) - estimate n h (fun x => f (false :: x)))

theorem lowOrder (n h : Nat) (f g : Statistic)
    (same : ∀ x, x.length = n → weight x ≤ h → f x = g x) :
    estimate n h f = estimate n h g := by
  induction n generalizing h f g with
  | zero => exact same [] rfl (Nat.zero_le _)
  | succ n ih =>
    cases h with
    | zero =>
      rw [estimate, estimate]
      apply ih
      exact fun x e w => same (false :: x) (congrArg Nat.succ e) w
    | succ h =>
      have a : ∀ x : List Bool, x.length = n → weight x ≤ h+1 →
          f (false :: x) = g (false :: x) :=
        fun x e w => same (false :: x) (congrArg Nat.succ e) w
      have b : ∀ x : List Bool, x.length = n → weight x ≤ h →
          f (true :: x) = g (true :: x) :=
        fun x e w => same (true :: x) (congrArg Nat.succ e) (Nat.succ_le_succ w)
      rw [estimate, estimate, ih _ _ _ a, ih _ _ _ b]
      rw [ih h (fun x => f (false :: x)) (fun x => g (false :: x))
          (fun x e w => a x e (Nat.le_succ_of_le w))]

private theorem rearrange (a b c d : Int) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [Int.add_assoc a b, Int.add_left_comm b c d, ← Int.add_assoc a c]

private theorem difference (a b c d : Int) :
    a + b - (c + d) = (a - c) + (b - d) := by
  rw [Int.sub_eq_add_neg, Int.neg_add, rearrange a b (-c) (-d),
      Int.sub_eq_add_neg, Int.sub_eq_add_neg]

theorem add (n h : Nat) (f g : Statistic) :
    estimate n h (fun x => f x + g x) = estimate n h f + estimate n h g := by
  induction n generalizing h f g with
  | zero => rfl
  | succ n ih =>
    cases h with
    | zero =>
      rw [estimate, estimate, estimate]
      exact ih 0 (fun x => f (false :: x)) (fun x => g (false :: x))
    | succ h =>
      rw [estimate, estimate, estimate]
      rw [ih (h+1) (fun x => f (false :: x)) (fun x => g (false :: x)),
          ih h (fun x => f (true :: x)) (fun x => g (true :: x)),
          ih h (fun x => f (false :: x)) (fun x => g (false :: x))]
      rw [difference, rearrange]

theorem exactOn (mask : List Bool) (h : Nat) (f : Statistic)
    (locality : depends mask f) (bound : weight mask ≤ h) :
    estimate mask.length h f = f (List.replicate mask.length true) := by
  induction mask generalizing h f with
  | nil => rfl
  | cons m ms ih =>
    rw [depends] at locality
    rw [List.length_cons,List.replicate_succ]
    cases m with
    | false =>
      rw [weight] at bound
      have eqn := locality.2.2 rfl
      rw [eqn]
      cases h with
      | zero =>
        rw [estimate]
        exact ih _ _ locality.1 bound
      | succ h =>
        have e := lowOrder ms.length h (fun x => f (true :: x)) (fun x => f (false :: x))
          (fun x _ _ => eqn x)
        rw [estimate, e, Int.sub_self, Int.add_zero]
        exact ih _ _ locality.1 bound
    | true =>
      rw [weight] at bound
      cases h with
      | zero => exact False.elim (Nat.not_succ_le_zero _ bound)
      | succ h =>
        have w := Nat.le_of_succ_le_succ bound
        rw [estimate, ih (h+1) _ locality.1 (Nat.le_succ_of_le w),
            ih h _ locality.2.1 w, ih h _ locality.1 w]
        rw [← Int.add_sub_assoc, Int.add_comm, Int.add_sub_cancel]

#print axioms lowOrder
#print axioms add
#print axioms exactOn
end SignedMomentDefaults
