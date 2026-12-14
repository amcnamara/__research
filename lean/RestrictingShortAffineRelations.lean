/- The basis indices in I are partitioned into polar components in J. -/
namespace RestrictingShortAffineRelations

variable {I J : Type}
abbrev Vec (I : Type) := I → Bool

def plus (a b : Vec I) : Vec I := fun i => a i ^^ b i
def cut (c : I → J) (side : J → Bool) (a : Vec I) : Vec I :=
  fun i => side (c i) && a i

inductive Span (gen : Vec I → Prop) : Vec I → Prop
  | zero : Span gen (fun _ => false)
  | use {a} : gen a → Span gen a
  | add {a b} : Span gen a → Span gen b → Span gen (plus a b)

def Supported (c : I → J) (T : J → Prop) (a : Vec I) : Prop :=
  ∀ i, a i = true → T (c i)

def Smaller (c : I → J) (T : J → Prop) (a : Vec I) : Prop :=
  Supported c T a ∧ ∃ j, T j ∧ ∀ i, c i = j → a i = false

variable {c : I → J} {T : J → Prop} {side : J → Bool}
variable {gen good : Vec I → Prop}

/-- The extra generators vanish on this unmarked group. -/
theorem cut_span (zero : good (fun _ => false))
    (add : ∀ a b, good a → good b → good (plus a b))
    (localize : ∀ a, gen a → good (cut c side a) ∨ cut c side a = fun _ => false)
    {a} (w : Span gen a) : good (cut c side a) := by
  induction w with
  | zero =>
    have e : cut c side (fun _ => false) = fun _ => false := by
      funext i
      simp [cut]
    rw [e]
    exact zero
  | use h =>
    rcases localize _ h with ok | van
    · exact ok
    · rw [van]
      exact zero
  | @add a b _ _ ha hb =>
    have e : cut c side (plus a b) = plus (cut c side a) (cut c side b) := by
      funext i
      simp only [cut, plus]
      cases side (c i) <;> simp
    rw [e]
    exact add _ _ ha hb

/-- An irreducible support cannot meet this group and its complement. -/
theorem split_relation (zero : good (fun _ => false))
    (add : ∀ a b, good a → good b → good (plus a b))
    (localize : ∀ a, gen a → good (cut c side a) ∨ cut c side a = fun _ => false)
    {j k} (tj : T j) (tk : T k) (sj : side j = true) (sk : side k = false)
    {a} (ok : good a) (ha : Supported c T a) (w : Span gen a) :
    ∃ b d, good b ∧ good d ∧ Smaller c T b ∧ Smaller c T d ∧ a = plus b d := by
  have hb := cut_span zero add localize w
  refine ⟨cut c side a, plus a (cut c side a), hb, add _ _ ok hb, ?_, ?_, ?_⟩
  · refine ⟨?_, k, tk, ?_⟩
    · intro i h
      exact ha i (Bool.and_eq_true _ _ |>.mp h).2
    · intro i eq
      simp [cut, eq, sk]
  · refine ⟨?_, j, tj, ?_⟩
    · intro i h
      apply ha i
      cases e : a i with
      | false => simp [plus, cut, e] at h
      | true => rfl
    · intro i eq
      simp [plus, cut, eq, sj]
  · funext i
    simp only [plus, cut]
    cases side (c i) <;> cases a i <;> rfl

#print axioms cut_span
#print axioms split_relation
end RestrictingShortAffineRelations
