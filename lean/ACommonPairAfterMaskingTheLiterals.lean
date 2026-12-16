import TwoTestsForSupportingACertificate

namespace CompactFusion.ProofTree

variable {I Z : Type*} {D T : DAG I Z} {x y z : Z} {g : I}

/-- A literal true at both ends of a Boolean interval is true on the
interval. Only this implication at the sources is needed. -/
theorem common_input (c : Cert D x (fun i => D.val i y) g)
    (src : ∀ i, D.node i = .source → D.val i x → D.val i y → D.val i z) :
    D.val g z := by
  induction c with
  | source op v k => exact src _ op v k
  | meet op _ _ _ a b => exact ((D.andGate op).2.2 z).mpr ⟨a,b⟩
  | fst op _ _ a => exact ((D.orGate op).2.2 z).mpr (.inl a)
  | snd op _ _ b => exact ((D.orGate op).2.2 z).mpr (.inr b)

/-- T views the new source ORs as its inputs. The equality predicate
can be computed once and shared by all these ORs. -/
structure Mask (D T : DAG I Z) (y : Z) : Prop where
  same : T.node = D.node
  lit : ∀ i, D.node i = .source → ∀ z, T.val i z ↔ D.val i z ∨ z = y

theorem Mask.all_names (m : Mask D T y) (z : Z) :
    ∀ i, T.val i z ↔ D.val i z ∨ z = y := by
  have aux : ∀ n i, D.depth i < n → (T.val i z ↔ D.val i z ∨ z = y) := by
    intro n
    induction n with
    | zero => intro i d; omega
    | succ n ih =>
      intro i d
      cases op : D.node i with
      | source => exact m.lit i op z
      | meet a b =>
        obtain ⟨da,db,e⟩ := D.andGate op
        have t : T.node i = .meet a b := by rw [m.same,op]
        rw [(T.andGate t).2.2 z, e z, ih a (by omega), ih b (by omega)]
        exact and_or_right.symm
      | join a b =>
        obtain ⟨da,db,e⟩ := D.orGate op
        have t : T.node i = .join a b := by rw [m.same,op]
        rw [(T.orGate t).2.2 z, e z, ih a (by omega), ih b (by omega)]
        constructor
        · rintro ((a|h)|(b|h))
          · exact .inl (.inl a)
          · exact .inr h
          · exact .inl (.inr b)
          · exact .inr h
        · rintro ((a|b)|h)
          · exact .inl (.inl a)
          · exact .inr (.inl b)
          · exact .inl (.inr h)
  exact fun i => aux (D.depth i + 1) i (Nat.lt_succ_self _)

theorem Mask.covers (m : Mask D T y) (hy : D.val g y) :
    (∀ z, T.val g z ↔ D.val g z) ∧ (∀ i, T.val i y) := by
  constructor
  · intro z
    rw [m.all_names z]
    constructor
    · rintro (v|rfl)
      · exact v
      · exact hy
    · exact Or.inl
  · exact fun i => (m.all_names y i).mpr (.inr rfl)

#print axioms common_input
#print axioms Mask.covers

end CompactFusion.ProofTree
