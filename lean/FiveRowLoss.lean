import Std

/-!
Literal five-row junction printers and their minimum loss at fixed source and anchor.
The source has an ordered list of three-literal rows, represented by a function on
its finite index type. Repeated uses of a source variable evaluate at the same bit.
-/

namespace FiveRow

structure Literal (α : Type) where
  site : α
  negative : Bool
deriving Repr, DecidableEq

def pos (v : α) : Literal α := ⟨v, false⟩
def neg (v : α) : Literal α := ⟨v, true⟩

def Literal.truth (l : Literal α) (w : α → Bool) : Bool :=
  if l.negative then !(w l.site) else w l.site

structure Row (α : Type) where
  first : Literal α
  second : Literal α
  third : Literal α
deriving Repr, DecidableEq

def miss (b : Bool) : Nat := if b then 0 else 1

def Row.loss (c : Row α) (w : α → Bool) : Nat :=
  miss (c.first.truth w || c.second.truth w || c.third.truth w)

def loss (w : α → Bool) : List (Row α) → Nat
  | [] => 0
  | c :: cs => c.loss w + loss w cs

theorem loss_append (w : α → Bool) (as bs : List (Row α)) :
    loss w (as ++ bs) = loss w as + loss w bs := by
  induction as with
  | nil => simp [loss]
  | cons a rest ih => simp [loss, ih, Nat.add_assoc]

inductive Printer | bare | decorated deriving Repr, DecidableEq
inductive Slot | first | second | third deriving Repr, DecidableEq

/-- A decoration exists only for a decorated printer. -/
inductive Aux (d : Printer) where
  | path (i : Slot)
  | right (i : Slot)
  | helper (i : Slot)
  | triangle (i : Slot) (present : d = .decorated)
  | pad
deriving DecidableEq

inductive Name (α : Type) (s : Nat) (d : Printer) where
  | source (v : α)
  | anchor
  | aux (clause : Fin s) (field : Aux d)
deriving DecidableEq

abbrev Completion (s : Nat) (d : Printer) := Fin s → Aux d → Bool

def extend (x : α → Bool) (root : Bool) (h : Completion s d) : Name α s d → Bool
  | .source v => x v
  | .anchor => root
  | .aux i f => h i f

def sourceLiteral (l : Literal α) : Literal (Name α s d) := ⟨.source l.site, l.negative⟩

def guards (u v : α) (l : Literal α) : List (Row α) :=
  [⟨pos u, neg v, l⟩, ⟨neg u, pos v, l⟩]

def triangles (u v : α) : Option α → List (Row α)
  | none => []
  | some y => [⟨pos u, pos v, pos y⟩, ⟨neg u, neg v, neg y⟩]

def packet (u v : α) (l : Literal α) (r z : α) (y : Option α) : List (Row α) :=
  guards u v l ++ (guards u v (pos r) ++ (⟨l, pos r, pos z⟩ :: triangles u v y))

def closing (u v p : α) : List (Row α) :=
  [⟨pos u, pos v, pos p⟩, ⟨neg u, neg v, pos p⟩,
   ⟨pos u, pos v, neg p⟩, ⟨neg u, neg v, neg p⟩]

def decoration (d : Printer) (i : Fin s) (j : Slot) : Option (Name α s d) :=
  if h : d = .decorated then some (.aux i (.triangle j h)) else none

def occurrence (d : Printer) (i : Fin s) (j : Slot) (u : Name α s d) (l : Literal α) :=
  packet u (.aux i (.path j)) (sourceLiteral l)
    (.aux i (.right j)) (.aux i (.helper j)) (decoration d i j)

def block (d : Printer) (i : Fin s) (c : Row α) : List (Row (Name α s d)) :=
  occurrence d i .first .anchor c.first ++
    (occurrence d i .second (.aux i (.path .first)) c.second ++
      (occurrence d i .third (.aux i (.path .second)) c.third ++
        closing .anchor (.aux i (.path .third)) (.aux i .pad)))

def printed (d : Printer) (F : Fin s → Row α) : List (Row (Name α s d)) :=
  (List.finRange s).flatMap (fun i => block d i (F i))

def sourceRows (F : Fin s → Row α) := (List.finRange s).map F

theorem block_length (d : Printer) (i : Fin s) (c : Row α) :
    (block d i c).length = (if d = .bare then 19 else 25) := by
  cases d <;> rfl

private theorem flat_length (xs : List ι) (f : ι → List β) (n : Nat)
    (h : ∀ i, (f i).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons i rest ih => simp [h, ih, Nat.succ_mul, Nat.add_comm]

theorem printed_length (d : Printer) (F : Fin s → Row α) :
    (printed d F).length = s * (if d = .bare then 19 else 25) := by
  simpa [printed] using flat_length (List.finRange s) _ _ (fun i => block_length d i (F i))

/-! Score the actual clauses before doing any minimization. -/

def edgeLoss (u v a : Bool) : Nat := if (u != v) && !a then 1 else 0
def closeLoss (u v : Bool) : Nat := if u == v then 1 else 0

private theorem guard_bits : ∀ u v a : Bool,
    miss (u || !v || a) + (miss (!u || v || a) + 0) = edgeLoss u v a := by decide

theorem guards_loss (w : α → Bool) (u v : α) (l : Literal α) :
    loss w (guards u v l) = edgeLoss (w u) (w v) (l.truth w) :=
  guard_bits (w u) (w v) (l.truth w)

private theorem close_bits : ∀ u v p : Bool, miss (u || v || p) +
    (miss (!u || !v || p) + (miss (u || v || !p) + (miss (!u || !v || !p) + 0))) =
    closeLoss u v := by decide

theorem closing_loss (w : α → Bool) (u v p : α) :
    loss w (closing u v p) = closeLoss (w u) (w v) :=
  close_bits (w u) (w v) (w p)

private theorem packet_lower (w : α → Bool) (u v : α) (l : Literal α) (r z : α)
    (y : Option α) : edgeLoss (w u) (w v) (l.truth w) ≤ loss w (packet u v l r z y) := by
  rw [packet, loss_append, guards_loss]
  exact Nat.le_add_right _ _

private theorem triangle_bits : ∀ u v : Bool,
    miss (u || v || !u) + (miss (!u || !v || !!u) + 0) = 0 := by decide

private theorem packet_clean (w : α → Bool) (u v : α) (l : Literal α) (r z : α)
    (y : Option α) (hr : w r = true) (hy : ∀ t, y = some t → w t = !(w u)) :
    loss w (packet u v l r z y) = edgeLoss (w u) (w v) (l.truth w) := by
  have tri : loss w (triangles u v y) = 0 := by
    cases y with
    | none => rfl
    | some t =>
      change miss (w u || w v || w t) + (miss (!(w u) || !(w v) || !(w t)) + 0) = 0
      rw [hy t rfl]
      exact triangle_bits (w u) (w v)
  simp [packet, loss_append, guards_loss, loss, Row.loss, pos, Literal.truth,
    hr, tri, edgeLoss, miss]

private theorem path_lower : ∀ a b c root p q r : Bool,
    miss (a || b || c) ≤ edgeLoss root p a + (edgeLoss p q b +
      (edgeLoss q r c + closeLoss root r)) := by decide

theorem block_lower (d : Printer) (i : Fin s) (c : Row α) (x : α → Bool)
    (root : Bool) (h : Completion s d) :
    c.loss x ≤ loss (extend x root h) (block d i c) := by
  let w := extend x root h
  have step (j : Slot) (u : Name α s d) (l : Literal α) :
      edgeLoss (w u) (h i (.path j)) (l.truth x) ≤ loss w (occurrence d i j u l) :=
    packet_lower w u (.aux i (.path j)) (sourceLiteral l)
      (.aux i (.right j)) (.aux i (.helper j)) (decoration d i j)
  simp only [block, loss_append, closing_loss]
  apply Nat.le_trans (path_lower (c.first.truth x) (c.second.truth x) (c.third.truth x)
    root (h i (.path .first)) (h i (.path .second)) (h i (.path .third)))
  exact Nat.add_le_add (step .first .anchor c.first)
    (Nat.add_le_add (step .second (.aux i (.path .first)) c.second)
      (Nat.add_le_add_right (step .third (.aux i (.path .second)) c.third) _))

structure Truths where
  first : Bool
  second : Bool
  third : Bool

def truths (c : Row α) (x : α → Bool) : Truths :=
  ⟨c.first.truth x, c.second.truth x, c.third.truth x⟩

/-- The path changes state at the first true source literal. -/
def afterBit (root : Bool) (a : Truths) (j : Slot) : Bool :=
  let hit := match j with
    | .first => a.first
    | .second => a.first || a.second
    | .third => a.first || a.second || a.third
  if hit then !root else root

def beforeBit (root : Bool) (a : Truths) : Slot → Bool
  | .first => root
  | .second => afterBit root a .first
  | .third => afterBit root a .second

def optimalAux (root : Bool) (a : Truths) : Aux d → Bool
  | .path j => afterBit root a j
  | .right _ | .helper _ => true
  | .triangle j _ => !(beforeBit root a j)
  | .pad => false

def optimalCompletion (d : Printer) (F : Fin s → Row α) (x : α → Bool)
    (root : Bool) : Completion s d := fun i => optimalAux root (truths (F i) x)

private theorem path_exact_bits : ∀ a b c root : Bool,
    let t : Truths := ⟨a, b, c⟩
    edgeLoss root (afterBit root t .first) a +
      (edgeLoss (afterBit root t .first) (afterBit root t .second) b +
       (edgeLoss (afterBit root t .second) (afterBit root t .third) c +
        closeLoss root (afterBit root t .third))) = miss (a || b || c) := by decide

theorem block_attained (d : Printer) (F : Fin s → Row α) (i : Fin s)
    (x : α → Bool) (root : Bool) :
    loss (extend x root (optimalCompletion d F x root)) (block d i (F i)) = (F i).loss x := by
  let w := extend x root (optimalCompletion d F x root)
  let a := truths (F i) x
  have step (j : Slot) (u : Name α s d) (l : Literal α)
      (hu : w u = beforeBit root a j) :
      loss w (occurrence d i j u l) = edgeLoss (w u) (afterBit root a j) (l.truth x) := by
    apply packet_clean w u _ _ _ _ _ rfl
    intro v hv
    cases d <;> simp [decoration] at hv
    subst v
    exact congrArg Bool.not hu.symm
  change loss w _ = _
  simp only [block, loss_append, closing_loss]
  rw [step .first _ _ rfl, step .second _ _ rfl, step .third _ _ rfl]
  exact path_exact_bits _ _ _ root

private theorem blocks_lower (indices : List ι) (F : ι → Row α) (G : ι → List (Row β))
    (x : α → Bool) (w : β → Bool) (h : ∀ i, (F i).loss x ≤ loss w (G i)) :
    loss x (indices.map F) ≤ loss w (indices.flatMap G) := by
  induction indices with
  | nil => exact Nat.le_refl 0
  | cons i rest ih =>
    simp only [List.map_cons, List.flatMap_cons, loss, loss_append]
    exact Nat.add_le_add (h i) ih

private theorem blocks_exact (indices : List ι) (F : ι → Row α) (G : ι → List (Row β))
    (x : α → Bool) (w : β → Bool) (h : ∀ i, loss w (G i) = (F i).loss x) :
    loss w (indices.flatMap G) = loss x (indices.map F) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.flatMap_cons, loss, loss_append, h, ih]

/-- At every fixed shared assignment and anchor, source loss is the attained minimum
of the literal printed loss over all assignments to all remaining named bits. -/
theorem pointwiseMinimum (d : Printer) (F : Fin s → Row (Fin q))
    (x : Fin q → Bool) (root : Bool) :
    (∀ h : Completion s d, loss x (sourceRows F) ≤ loss (extend x root h) (printed d F)) ∧
    loss (extend x root (optimalCompletion d F x root)) (printed d F) =
      loss x (sourceRows F) := by
  constructor
  · intro h
    exact blocks_lower _ _ _ _ _ (fun i => block_lower d i (F i) x root h)
  · exact blocks_exact _ _ _ _ _ (fun i => block_attained d F i x root)

end FiveRow

#print axioms FiveRow.pointwiseMinimum
