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

/-! The positive integer names allocated by the literal printer. -/

def stride : Printer → Nat | .bare => 3 | .decorated => 4
def width (d : Printer) := 3 * stride d + 1
def Slot.index : Slot → Nat | .first => 0 | .second => 1 | .third => 2

def offset : Aux d → Nat
  | .path j => j.index * stride d
  | .right j => j.index * stride d + 1
  | .helper j => j.index * stride d + 2
  | .triangle j _ => j.index * stride d + 3
  | .pad => 3 * stride d

def fields (d : Printer) : List (Aux d) :=
  let edge (j : Slot) : List (Aux d) := [.path j, .right j, .helper j] ++
    (if h : d = .decorated then [.triangle j h] else [])
  edge .first ++ edge .second ++ edge .third ++ [.pad]

private theorem offset_bounds (a : Aux d) :
    offset a < width d ∧ (fields d)[offset a]? = some a := by
  cases d <;> cases a with
  | path j | right j | helper j => cases j <;> decide
  | triangle j h => cases h <;> cases j <;> decide
  | pad => decide

/-- Positive site numbers. The anchor follows the source sites; blocks follow the anchor. -/
def number : Name (Fin q) s d → Nat
  | .source v => v.val + 1
  | .anchor => q + 1
  | .aux i a => q + 2 + (width d * i.val + offset a)

def decode (q s : Nat) (d : Printer) (k : Nat) : Option (Name (Fin q) s d) :=
  if hz : k = 0 then none
  else if hv : k ≤ q then some (.source ⟨k-1, by omega⟩)
  else if k = q + 1 then some .anchor
  else
    let j := k - (q + 2)
    if hi : j / width d < s then
      ((fields d)[j % width d]?).map (Name.aux ⟨j / width d, hi⟩)
    else none

theorem decode_number (v : Name (Fin q) s d) : decode q s d (number v) = some v := by
  cases v with
  | source v => simp [decode, number, Nat.succ_le_of_lt v.isLt]
  | anchor => simp [decode, number]
  | aux i a =>
    have hp : 0 < width d := by cases d <;> decide
    obtain ⟨hlt, hlookup⟩ := offset_bounds a
    have hd : (width d * i.val + offset a) / width d = i.val := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hm : (width d * i.val + offset a) % width d = offset a := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hv : ¬ q + 2 + (width d * i.val + offset a) ≤ q := by omega
    have ha : q + 2 + (width d * i.val + offset a) ≠ q + 1 := by omega
    have hz : q + 2 + (width d * i.val + offset a) ≠ 0 := by omega
    have raw : q + 2 + (width d * i.val + offset a) - (q+2) =
        width d * i.val + offset a := by omega
    simp [number, decode, hz, hv, ha, raw, hd, hm, i.isLt, hlookup]

def Row.rename (c : Row α) (f : α → β) : Row β :=
  let lift (l : Literal α) : Literal β := ⟨f l.site, l.negative⟩
  ⟨lift c.first, lift c.second, lift c.third⟩

def numbered (d : Printer) (F : Fin s → Row (Fin q)) : List (Row Nat) :=
  (printed d F).map (fun c => c.rename number)

theorem number_inj {u v : Name (Fin q) s d} (h : number u = number v) : u = v := by
  have eq := congrArg (decode q s d) h
  simpa only [decode_number, Option.some.injEq] using eq

theorem number_range (v : Name (Fin q) s d) : 0 < number v ∧ number v ≤ q+1+width d*s := by
  cases v with
  | source i => have := i.isLt; simp only [number]; omega
  | anchor => simp [number]
  | aux i a =>
    have h := (offset_bounds a).1
    have hi := Nat.mul_le_mul_left (width d) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ] at hi
    simp only [number]
    omega

def Row.proper (c : Row α) : Prop :=
  c.first.site ≠ c.second.site ∧ c.first.site ≠ c.third.site ∧ c.second.site ≠ c.third.site

private theorem block_proper (d : Printer) (i : Fin s) (c : Row α) :
    ∀ t ∈ block d i c, t.proper := by
  cases d <;> simp [block, occurrence, packet, guards, triangles, decoration, closing,
    Row.proper, pos, neg, sourceLiteral]

theorem numbered_proper (d : Printer) (F : Fin s → Row (Fin q)) :
    ∀ t ∈ numbered d F, t.proper := by
  intro t ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
  obtain ⟨h₁, h₂, h₃⟩ := block_proper d i (F i) c hi
  exact ⟨fun eq => h₁ (number_inj eq), fun eq => h₂ (number_inj eq),
    fun eq => h₃ (number_inj eq)⟩

private theorem loss_rename (rows : List (Row α)) (f : α → β) (w : β → Bool) :
    loss w (rows.map (fun c => c.rename f)) = loss (fun v => w (f v)) rows := by
  induction rows with
  | nil => rfl
  | cons c rest ih =>
    change (c.rename f).loss w + _ = c.loss (fun v => w (f v)) + _
    rw [ih]
    rfl

private theorem loss_congr (rows : List (Row α)) (u v : α → Bool) (h : ∀ a, u a = v a) :
    loss u rows = loss v rows := by
  induction rows with
  | nil => rfl
  | cons c cs ih => simp only [loss, Row.loss, Literal.truth, h, ih]

def fixed (w : Nat → Bool) (x : Fin q → Bool) (root : Bool) : Prop :=
  (∀ v : Fin q, w (v.val + 1) = x v) ∧ w (q+1) = root

def optimalWord (d : Printer) (F : Fin s → Row (Fin q)) (x : Fin q → Bool)
    (root : Bool) (k : Nat) : Bool :=
  match decode q s d k with
  | some v => extend x root (optimalCompletion d F x root) v
  | none => false

private theorem optimal_read (d : Printer) (F : Fin s → Row (Fin q)) (x : Fin q → Bool)
    (root : Bool) (v : Name (Fin q) s d) :
    optimalWord d F x root (number v) = extend x root (optimalCompletion d F x root) v := by
  simp [optimalWord, decode_number]

/-- The same attained minimum for arbitrary assignments to the original integer site numbers. -/
theorem numberedPointwiseMinimum (d : Printer) (F : Fin s → Row (Fin q))
    (x : Fin q → Bool) (root : Bool) :
    (∀ w : Nat → Bool, fixed w x root → loss x (sourceRows F) ≤ loss w (numbered d F)) ∧
    fixed (optimalWord d F x root) x root ∧
    loss (optimalWord d F x root) (numbered d F) = loss x (sourceRows F) := by
  obtain ⟨lower, upper⟩ := pointwiseMinimum d F x root
  constructor
  · intro w hw
    let h : Completion s d := fun i a => w (number (Name.aux i a : Name (Fin q) s d))
    have agrees (v : Name (Fin q) s d) : w (number v) = extend x root h v := by
      cases v with
      | source v => exact hw.1 v
      | anchor => exact hw.2
      | aux i a => rfl
    rw [numbered, loss_rename, loss_congr _ _ _ agrees]
    exact lower h
  · constructor
    · exact ⟨fun i => optimal_read d F x root (.source i), optimal_read d F x root .anchor⟩
    · rw [numbered, loss_rename, loss_congr _ _ _ (optimal_read d F x root)]
      exact upper

end FiveRow

#print axioms FiveRow.pointwiseMinimum
#print axioms FiveRow.numberedPointwiseMinimum
