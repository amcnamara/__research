import CompactFusionMasks

/-!
A true-to-false change can be followed down a shared circuit. For comparable
permission inputs, only the positive sources of the deleted permissions can
start such a change. This argument never assumes the circuit or a gate is
monotone as a function of the permission bits.
-/

namespace CompactFusion.DAG

variable {I Z : Type*} (D : DAG I Z)

/-- One wire, directed towards the output. -/
def Uses (a g : I) : Prop :=
  ∃ b, D.node g = .meet a b ∨ D.node g = .meet b a ∨
    D.node g = .join a b ∨ D.node g = .join b a

/-- A path from a name in `S` that does not contain `k`, including its ends. -/
inductive Avoid (S : I → Prop) (k : I) : I → Prop
  | start {a} (ha : S a) (hn : a ≠ k) : Avoid S k a
  | step {a g} (p : Avoid S k a) (wire : D.Uses a g) (hn : g ≠ k) : Avoid S k g

/-- The only possible source drops on changing the input from `x` to `y`
belong to `S`. Constants and negative permissions can bypass the chosen gate. -/
def From (S : I → Prop) (x y : Z) : Prop :=
  ∀ a, D.node a = .source → D.val a x → ¬ D.val a y → S a

variable {D} {S : I → Prop} {k g : I} {x y : Z}

theorem through (src : D.From S x y) (cut : ¬ D.Avoid S k g)
    (yes : D.val g x) (no : ¬ D.val g y) : D.val k x ∧ ¬ D.val k y ∧ D.depth k ≤ D.depth g := by
  by_contra h
  apply cut
  suffices run : ∀ n j, D.depth j < n → D.depth j ≤ D.depth g → D.val j x → ¬ D.val j y → D.Avoid S k j from
    run (D.depth g + 1) g (Nat.lt_succ_self _) le_rfl yes no
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj lim v w
    have ne : j ≠ k := fun eq => h (eq ▸ (show D.val j x ∧ ¬ D.val j y ∧ D.depth j ≤ D.depth g from ⟨v, w, lim⟩))
    cases op : D.node j with
    | source => exact .start (src j op v w) ne
    | meet a b =>
      obtain ⟨la, lb, eq⟩ := D.andGate op
      obtain ⟨ax, bx⟩ := (eq x).mp v
      by_cases ay : D.val a y
      · have by' : ¬ D.val b y := fun t => w ((eq y).mpr ⟨ay, t⟩)
        exact .step (ih b (by omega) (by omega) bx by') ⟨a, .inr (.inl op)⟩ ne
      · exact .step (ih a (by omega) (by omega) ax ay) ⟨b, .inl op⟩ ne
    | join a b =>
      obtain ⟨la, lb, eq⟩ := D.orGate op
      rcases (eq x).mp v with ax | bx
      · have ay : ¬ D.val a y := fun t => w ((eq y).mpr (.inl t))
        exact .step (ih a (by omega) (by omega) ax ay) ⟨b, .inr (.inr (.inl op))⟩ ne
      · have by' : ¬ D.val b y := fun t => w ((eq y).mpr (.inr t))
        exact .step (ih b (by omega) (by omega) bx by') ⟨a, .inr (.inr (.inr op))⟩ ne

/-- A common gate decides every point between two opposite output values.
In a permission square take `lo` to be 00, `hi` to be 11 and `S` to consist
of the two corresponding positive literals. -/
theorem between {lo hi z : Z} (cut : ¬ D.Avoid S k g)
    (down : D.From S z lo) (up : D.From S hi z)
    (off : ¬ D.val g lo) (on : D.val g hi) : D.val k z ↔ D.val g z := by
  constructor
  · intro kz
    by_contra no
    exact (through up cut on no).2.1 kz
  · intro gz
    exact (through down cut gz off).1

/-- A weaker bottleneck. The first permission enters only at
this OR. The second enters only through its input `h`. The other input `h` may be shared at will.
At the top of the square it must discriminate the two forced choices. -/
theorem distinguish {a h : I} {T : I → Prop} {top left right : Z}
    (gate : D.node k = .join a h) (toOut : ¬ D.Avoid S k g)
    (toOther : ¬ D.Avoid S k h) (other : ¬ D.Avoid T h g)
    (dropFirst : D.From S top right) (dropSecond : D.From T top left)
    (on : D.val g top) :
    (¬ D.val g right → ¬ D.val h top) ∧ (¬ D.val g left → D.val h top) := by
  constructor
  · intro off ht
    have kr := (through dropFirst toOut on off).2.1
    have hr : ¬ D.val h right := fun t => kr (((D.orGate gate).2.2 right).mpr (.inr t))
    exact (Nat.not_le_of_lt (D.orGate gate).2.1) (through dropFirst toOther ht hr).2.2
  · intro off
    exact (through dropSecond other on off).1

/-- The forced choices implement a new test when the signal is antitone
in a third bit. At zero only the first alternative can work. At one the
second alternative always works, while the first still requires `F`. -/
theorem recoverComplement {F : Prop} {zero one : Z}
    (first : F → ¬ D.val g zero) (second : ¬ F → D.val g one)
    (anti : D.val g one → D.val g zero) : D.val g one ↔ ¬ F := by
  exact ⟨fun hit hf => first hf (anti hit), second⟩

/-- Reversing the assignments of the two alternatives gives the increasing
case, with a direct test in place of a complemented one. -/
theorem recoverValue {F : Prop} {zero one : Z}
    (first : ¬ F → ¬ D.val g one) (second : F → D.val g zero)
    (mono : D.val g zero → D.val g one) : D.val g one ↔ F := by
  constructor
  · intro hit
    by_contra bad
    exact first bad hit
  · exact fun hf => mono (second hf)

/-- With no other access to the selector, monotonicity of the output
suffices to delete its negative input. `R` is the entire context above the
shared result. The two arms may be arbitrary functions of other bits. -/
theorem removeNegativeSelector (R : Prop → Prop) (a b x : Prop)
    (context : ∀ {s t}, (s → t) → R s → R t) (increasing : R b → R a) :
    R ((x ∧ a) ∨ (¬ x ∧ b)) ↔ R (a ∧ (x ∨ b)) := by
  by_cases hx : x
  · simp [hx]
  simp only [hx, false_and, not_false_eq_true, true_and, false_or]
  constructor
  · intro rb
    by_cases ha : a
    · exact context (fun hb => ⟨ha, hb⟩) rb
    · exact context (fun h => False.elim (ha h)) (increasing rb)
  · exact context And.right

end CompactFusion.DAG

#print axioms CompactFusion.DAG.between
#print axioms CompactFusion.DAG.distinguish
#print axioms CompactFusion.DAG.recoverComplement
#print axioms CompactFusion.DAG.recoverValue
#print axioms CompactFusion.DAG.removeNegativeSelector
