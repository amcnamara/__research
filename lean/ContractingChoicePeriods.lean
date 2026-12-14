/-!
One actual period in one summand suffices for exact projection.
Meet two distinct edges at a and name the other endpoints b,c.
The second result concerns incident edges of a binary graphic representation.
-/
namespace ContractingChoicePeriods

theorem absorb {V W : Type} (add : V → V → V) (q : V → W)
    (p : V) (fiber : ∀ x y, q x = q y → x = y ∨ add x p = y)
    (move : ∀ x z, add (add x z) p = add (add x p) z)
    (M T : V → Prop) (period : ∀ x, M x → M (add x p)) (d : V) :
    (∃ x z, M x ∧ T z ∧ q (add x z) = q d) ↔
    (∃ x z, M x ∧ T z ∧ add x z = d) := by
  constructor
  · rintro ⟨x, z, hx, hz, eq⟩
    rcases fiber _ _ eq with h | h
    · exact ⟨x, z, hx, hz, h⟩
    · exact ⟨add x p, z, period _ hx, hz, (move x z).symm.trans h⟩
  · rintro ⟨x, z, hx, hz, eq⟩
    exact ⟨x, z, hx, hz, congrArg q eq⟩

variable {V : Type}

def Edge (S : V → Prop) (u v : V) : Prop :=
  ∀ x, S x ↔ x = u ∨ x = v

theorem starOrTriangle (E : (V → Prop) → Prop)
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pair : ∀ S, E S → ∀ x y, S x → S y → x ≠ y → Edge S x y)
    (left : ∀ S, E S → S a ∨ S b) (right : ∀ S, E S → S a ∨ S c)
    (meet : ∀ S T, E S → E T → ∃ x, S x ∧ T x)
    (mem : ∀ S, E S → Decidable (S a))
    (dec : Decidable (∃ S, E S ∧ ¬ S a)) :
    (∀ S, E S → S a) ∨
    (∀ S, E S → Edge S a b ∨ Edge S a c ∨ Edge S b c) := by
  have away : ∀ S, E S → ¬ S a → Edge S b c :=
    fun S h no => pair _ h _ _ ((left _ h).resolve_left no)
      ((right _ h).resolve_left no) bc
  cases dec with
  | isFalse no =>
    left
    intro S h
    cases mem _ h with
    | isTrue ok => exact ok
    | isFalse bad => exact (no ⟨S, h, bad⟩).elim
  | isTrue yes =>
    right
    obtain ⟨T, ht, nt⟩ := yes
    intro S hs
    letI := mem S hs
    by_cases ha : S a
    · obtain ⟨x, hx, hy⟩ := meet S T hs ht
      rcases (away T ht nt x).mp hy with e | e
      · exact Or.inl (pair _ hs _ _ ha (e ▸ hx) ab)
      · exact Or.inr (Or.inl (pair _ hs _ _ ha (e ▸ hx) ac))
    · exact Or.inr (Or.inr (away _ hs ha))

#print axioms absorb
#print axioms starOrTriangle

end ContractingChoicePeriods
