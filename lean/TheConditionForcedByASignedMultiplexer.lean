import TheWholeConditionSeenFromAnActiveNegativeBranch

namespace CompactFusion.ProofTree

variable {I Z : Type*} {D : DAG I Z} {Y H : Z → Prop} {pos : I → Prop}
    {x : Z} {g a b d r : I}

/-- The property need not be a signal of the original circuit. -/
def Guarded (D : DAG I Z) (Y H : Z → Prop) (pos : I → Prop) (x : Z)
    (g : I) (A : Z → Prop) : Prop :=
  (D.val g ≤ A) ∧ (Reduced D Y H pos x g → ∀ y, H y → A y)

theorem guarded_product {A : Z → Prop} (meet : D.node g = .meet a b)
    (sub : Guarded D Y H pos x a A ∨ Guarded D Y H pos x b A) :
    Guarded D Y H pos x g A := by
  have le : D.val g ≤ A := by
    intro y v
    obtain ⟨l,r⟩ := ((D.andGate meet).2.2 y).mp v
    rcases sub with s | s
    · exact s.1 y l
    · exact s.1 y r
  refine ⟨le,?_⟩
  intro hit
  cases hit with
  | held hold => exact fun y hy => le y (hold y hy).value
  | input h _ _ | left h _ | right h _ => rw [h] at meet; contradiction
  | both h l r =>
    rw [h] at meet
    cases meet
    rcases sub with s | s
    · exact s.2 l
    · exact s.2 r

/-- The true branch includes an arbitrary positive factor r. It need
not stay true off x. The entire condition still satisfies d or g. -/
theorem mux_guard (hx : H x) (join : D.node g = .join a b)
    (meet : D.node a = .meet d r)
    (neg : Reduced D Y H pos x d → ∀ y, H y → D.val d y)
    (low : ¬ D.val b x) :
    Guarded D Y H pos x g (fun y => D.val d y ∨ D.val g y) := by
  have m : Guarded D Y H pos x d (D.val d) := ⟨fun _ h => h,neg⟩
  have n := guarded_product meet (Or.inl m)
  refine ⟨fun _ v => Or.inr v, ?_⟩
  intro hit
  cases hit with
  | held hold => exact fun y hy => Or.inr (hold y hy).value
  | input h _ _ | both h _ _ => rw [h] at join; contradiction
  | left h l =>
    rw [h] at join
    cases join
    exact fun y hy => Or.inl (n.2 l y hy)
  | right h l =>
    rw [h] at join
    cases join
    exact False.elim (low (l.value hx))

#print axioms guarded_product
#print axioms mux_guard

end CompactFusion.ProofTree
