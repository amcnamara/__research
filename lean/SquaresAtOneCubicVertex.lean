import Std

namespace SquarePartition

variable {V A B : Type} {E : V → V → Prop} {p : V → A} {q : V → B}

def Subcubic (E : V → V → Prop) :=
  ∀ v a b c d, E v a → E v b → E v c → E v d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c = d

/-- A cell partition with its internal neighbour pairs explicitly given. -/
def Square (E : V → V → Prop) (p : V → A) :=
  ∀ v, ∃ a b t, E v a ∧ E v b ∧ a ≠ b ∧ E t a ∧ E t b ∧
    (∀ x, E v x → (p x = p v ↔ x = a ∨ x = b)) ∧
    (∀ x, p x = p v ↔ x = v ∨ x = a ∨ x = b ∨ x = t)

def Same (p : V → A) (q : V → B) (v : V) :=
  ∀ x, p x = p v ↔ q x = q v

variable [DecidableEq A] [DecidableEq B]

theorem forced (deg : Subcubic E) (Q : Square E q) {t a b : V}
    (ta : E t a) (tb : E t b) (ne : a ≠ b) (eq : q a = q b) : q t = q a := by
  obtain ⟨c,d,_,tc,td,cd,_,_,_,h⟩ := Q t
  have C : q c = q t := (h c).2 (.inr (.inl rfl))
  have D : q d = q t := (h d).2 (.inr (.inr (.inl rfl)))
  by_cases bad : q t = q a
  · exact bad
  exfalso
  exact cd (deg t a b c d ta tb tc td ne
    (fun e => bad (C.symm.trans (congrArg q e.symm)))
    (fun e => bad (D.symm.trans (congrArg q e.symm)))
    (fun e => bad (C.symm.trans ((congrArg q e.symm).trans eq.symm)))
    (fun e => bad (D.symm.trans ((congrArg q e.symm).trans eq.symm))))

omit [DecidableEq A] in
theorem corner (deg : Subcubic E) (P : Square E p) (Q : Square E q) (v : V)
    (H : ∀ x, E v x → p x = p v → q x = q v) :
    ∀ y, p y = p v → q y = q v := by
  obtain ⟨a,b,t,va,vb,ab,ta,tb,h,m⟩ := P v
  have A := H a va ((h a va).2 (.inl rfl))
  have B := H b vb ((h b vb).2 (.inr rfl))
  intro y Y
  rcases (m y).1 Y with rfl|rfl|rfl|rfl
  · rfl
  · exact A
  · exact B
  · exact (forced deg Q ta tb ab (A.trans B.symm)).trans A

theorem across (deg : Subcubic E) (P : Square E p) (Q : Square E q)
    {u v : V} (H : Same p q u) (vu : E v u) : ∀ y, p y = p v → q y = q v := by
  by_cases uv : p v = p u
  · exact fun y h => ((H y).1 (h.trans uv)).trans ((H v).1 uv).symm
  apply corner deg P Q v
  obtain ⟨a,b,_,va,vb,ab,_,_,h,_⟩ := Q v
  have A := (h a va).2 (.inl rfl)
  have B := (h b vb).2 (.inr rfl)
  have U : q u ≠ q v := fun z => uv ((H v).2 z.symm)
  intro y vy Y
  by_cases Z : q y = q v
  · exact Z
  exfalso
  have e := deg v a b u y va vb vu vy ab
    (fun e => U ((congrArg q e.symm).trans A))
    (fun e => Z ((congrArg q e.symm).trans A))
    (fun e => U ((congrArg q e.symm).trans B))
    (fun e => Z ((congrArg q e.symm).trans B))
  exact uv (Y.symm.trans (congrArg p e.symm))

theorem propagate (deg : Subcubic E) (P : Square E p) (Q : Square E q) (r : V)
    (reach : ∀ S : V → Prop, S r → (∀ u v, S u → E v u → S v) → ∀ v, S v)
    (root : ∀ x, E r x → (p x = p r ↔ q x = q r)) : ∀ v, Same p q v := by
  apply reach (Same p q)
  · intro x
    exact ⟨corner deg P Q r (fun y h => (root y h).1) x,
           corner deg Q P r (fun y h => (root y h).2) x⟩
  · intro u v H vu x
    exact ⟨across deg P Q H vu x, across deg Q P (fun y => (H y).symm) vu x⟩

#print axioms propagate

end SquarePartition
