import UsingConstantSupportedGatesOnOneCell

namespace CompactFusion.ProofTree

variable {I Z : Type*} {D : DAG I Z} {Y H : Z → Prop} {pos : I → Prop}
    {x : Z} {g a b : I}

/-- An active negative-only cone has one reduced value throughout H.
Ordinary gates, held names and fan-out are allowed. -/
theorem through_negative (cut : I → Prop)
    (leaves : ∀ i, cut i → D.node i = .source → ¬ pos i)
    (ands : ∀ i j k, cut i → D.node i = .meet j k → cut j ∧ cut k)
    (ors : ∀ i j k, cut i → D.node i = .join j k → cut j ∧ cut k)
    (hit : Reduced D Y H pos x g) (neg : cut g) :
    ∀ y, H y → D.val g y := by
  induction hit with
  | held hold => exact fun y hy => (hold y hy).value
  | input h p _ => exact False.elim (leaves _ neg h p)
  | both h _ _ i j =>
    obtain ⟨c,d⟩ := ands _ _ _ neg h
    exact fun y hy => ((D.andGate h).2.2 y).mpr ⟨i c y hy,j d y hy⟩
  | left h _ i =>
    exact fun y hy => ((D.orGate h).2.2 y).mpr (.inl (i (ors _ _ _ neg h).1 y hy))
  | right h _ i =>
    exact fun y hy => ((D.orGate h).2.2 y).mpr (.inr (i (ors _ _ _ neg h).2 y hy))

/-- The low branch is false at the very sample where the trial works. -/
theorem forced_block (hit : Reduced D Y H pos x g) (hx : H x)
    (join : D.node g = .join a b)
    (const : Reduced D Y H pos x a → ∀ y, H y → D.val a y)
    (low : ¬ D.val b x) :
    ∀ y, H y → D.val g y := by
  cases hit with
  | held hold => exact fun y hy => (hold y hy).value
  | input h _ _ | both h _ _ => rw [h] at join; contradiction
  | left h r =>
    rw [h] at join
    cases join
    exact fun y hy => ((D.orGate h).2.2 y).mpr (.inl (const r y hy))
  | right h r =>
    rw [h] at join
    cases join
    exact False.elim (low (r.value hx))

def Forced (D : DAG I Z) (Y H : Z → Prop) (pos : I → Prop) (x : Z)
    (g t : I) : Prop :=
  (D.val g ≤ D.val t) ∧
  (Reduced D Y H pos x g → ∀ y, H y → D.val t y)

/-- Include a sibling on either side and continue up the conjunction.
The sibling might be an entirely unrelated condition. -/
theorem forced_in_product {t : I} (meet : D.node g = .meet a b)
    (sub : Forced D Y H pos x a t ∨ Forced D Y H pos x b t) :
    Forced D Y H pos x g t := by
  have le : D.val g ≤ D.val t := by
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

#print axioms through_negative
#print axioms forced_block
#print axioms forced_in_product

end CompactFusion.ProofTree
