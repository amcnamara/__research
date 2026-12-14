/- A state is the cumulative span of normal vectors. A plane meets a state
   when they share a nonzero normal. Each representative shares a normal
   with the requested plane, so including the representative meets it. -/
namespace PolarFamilies

structure Data (S P : Type) where
  sub : S → S → Prop
  incl : P → S → Prop
  meets : P → S → Prop
  same : ∀ p s, incl p s → meets p s
  mono : ∀ {p s t}, meets p s → sub s t → meets p t
  trans : ∀ {s t u}, sub s t → sub t u → sub s u
  add : S → P → S
  upper : ∀ {s t p}, sub s t → incl p t → sub (add s p) t
  rep : P → P
  shared : ∀ {s p}, incl (rep p) s → meets p s
  close : S → P → S
  extendsState : ∀ s p, sub s (close s p)
  containsRep : ∀ s p, incl (rep p) (close s p)
  saturates : ∀ s p q, meets q (close s p) → incl q (close s p)

variable {S P : Type} (D : Data S P)

def Closed (s : S) := ∀ p, D.meets p s → D.incl p s

inductive Plan : S → S → Nat → Prop
  | done (s) : Plan s s 0
  | cheap {s t k} (p) : D.meets p s → Plan (D.add s p) t k → Plan s t k
  | jump {s t k} (p) : Plan (D.add s p) t k → Plan s t (k+1)

inductive Covers : S → S → Nat → Prop
  | done {s t k} : D.sub t s → Covers s t k
  | more {s t k} : Covers s t k → Covers s t (k+1)
  | step {s t k} (p) : ¬ D.meets (D.rep p) s →
      Covers (D.close s p) t k → Covers s t (k+1)

theorem cover {s t k} (plan : Plan D s t k)
    [∀ (p : P) (r : S), Decidable (D.meets p r)] :
    ∀ c, Closed D c → D.sub s c → Covers D c t k := by
  induction plan with
  | done s => exact fun _ _ h => .done h
  | cheap p hit _ ih =>
    intro c h inc
    exact ih c h (D.upper inc (h p (D.mono hit inc)))
  | jump p _ ih =>
    intro c h inc
    by_cases yes : D.meets (D.rep p) c
    · exact .more (ih c h (D.upper inc (h p (D.shared (h _ yes)))))
    · apply Covers.step p yes
      apply ih _ (D.saturates c p)
      exact D.upper (D.trans inc (D.extendsState c p))
        (D.saturates c p p (D.shared (D.containsRep c p)))

#print axioms cover
end PolarFamilies
