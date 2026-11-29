import Std.Tactic

/-! Finite parity signatures on three independent clause copies. -/
namespace ThreeDevice

inductive Slot | first | middle | last
  deriving DecidableEq, Repr, Inhabited

structure Triple (α : Type) where
  x : α
  y : α
  z : α
  deriving DecidableEq, Repr, Inhabited

abbrev LocalAtom := Triple (Triple Bool)
abbrev Address := Triple Slot
abbrev Point := Triple Bool

def slots : List Slot := [.first, .middle, .last]
def triples (s : List α) : List (Triple α) :=
  s.flatMap fun x => s.flatMap fun y => s.map fun z => ⟨x,y,z⟩
def cube : List Point := triples [false,true]
def addresses : List Address := triples slots

def lookup (x : Triple α) : Slot → α
  | .first => x.x | .middle => x.y | .last => x.z

def observe (w : LocalAtom) (a : Address) : Point :=
  ⟨lookup w.x a.x, lookup w.y a.y, lookup w.z a.z⟩

def dropSlot (d : Slot) (u : Triple α) : α × α :=
  match d with
  | .first => (u.y,u.z) | .middle => (u.x,u.z) | .last => (u.x,u.y)

def insertAt (d : Slot) (p : α × α) (v : α) : Triple α :=
  match d with
  | .first => ⟨v,p.1,p.2⟩ | .middle => ⟨p.1,v,p.2⟩ | .last => ⟨p.1,p.2,v⟩

def replaceAt (d : Slot) (a : Address) (s : Slot) := insertAt d (dropSlot d a) s

def parity (f : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => f x ^^ parity f xs

def signature (ws : List LocalAtom) (a : Address) (t : Point) : Bool :=
  parity (fun w => decide (observe w a = t)) ws

def marginal (g : Point → Bool) (d : Slot) (p : Bool × Bool) : Bool :=
  g (insertAt d p false) ^^ g (insertAt d p true)

def countOn (s : List α) (p : α → Bool) : Nat := (s.filter p).length

theorem parity_append (f : α → Bool) (xs ys : List α) :
    parity f (xs ++ ys) = (parity f xs ^^ parity f ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp [parity, ih, Bool.xor_assoc]

private theorem xor_cross (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem corners (d : Slot) (p : Bool × Bool) (t : Point) :
    (decide (t = insertAt d p false) ^^ decide (t = insertAt d p true)) =
      decide (dropSlot d t = p) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨x,y,z⟩ := t
  cases d <;> cases i <;> cases j <;> cases x <;> cases y <;> cases z <;> decide

theorem marginal_signature (ws : List LocalAtom) (a : Address) (d : Slot) (p : Bool × Bool) :
    marginal (signature ws a) d p = parity (fun w => decide (dropSlot d (observe w a) = p)) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((_ ^^ _) ^^ (_ ^^ _)) = (_ ^^ _)
    rw [xor_cross, corners]
    change (_ ^^ marginal (signature ws a) d p) = _
    rw [ih]

private theorem omit_observe (d : Slot) (a : Address) (w : LocalAtom) (s : Slot) :
    dropSlot d (observe w (replaceAt d a s)) = dropSlot d (observe w a) := by
  cases d <;> rfl

theorem marginal_persists (ws : List LocalAtom) (a : Address) (d : Slot)
    (p : Bool × Bool) (s : Slot) :
    marginal (signature ws (replaceAt d a s)) d p = marginal (signature ws a) d p := by
  simp only [marginal_signature, omit_observe]

private theorem xor_false_eq (a b : Bool) (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-- A vanishing XOR on every edge makes the binary cube constant. -/
theorem zero_pair_marginals (g : Point → Bool) (h : ∀ d p, marginal g d p = false)
    (u : Point) : g u = g ⟨false,false,false⟩ := by
  obtain ⟨x,y,z⟩ := u
  have X : g ⟨false,y,z⟩ = g ⟨true,y,z⟩ := xor_false_eq _ _ (h .first (y,z))
  have Y : g ⟨false,false,z⟩ = g ⟨false,true,z⟩ := xor_false_eq _ _ (h .middle (false,z))
  have Z : g ⟨false,false,false⟩ = g ⟨false,false,true⟩ := xor_false_eq _ _ (h .last (false,false))
  calc
    g ⟨x,y,z⟩ = g ⟨false,y,z⟩ := by cases x <;> first | rfl | exact X.symm
    _ = g ⟨false,false,z⟩ := by cases y <;> first | rfl | exact Y.symm
    _ = g ⟨false,false,false⟩ := by cases z <;> first | rfl | exact Z.symm

theorem nonempty_zero_marginals_full (g : Point → Bool) (h : ∀ d p, marginal g d p = false)
    (t : Point) (ht : g t = true) : ∀ u, g u = true := by
  intro u
  exact (zero_pair_marginals g h u).trans ((zero_pair_marginals g h t).symm.trans ht)

private theorem count_xor (s : List α) (f g : α → Bool) :
    countOn s (fun x => f x ^^ g x) ≤ countOn s f + countOn s g := by
  induction s with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x <;>
      simp_all [countOn, List.filter_cons] <;> omega

private theorem count_point (u : Point) : countOn cube (fun t => decide (u = t)) = 1 := by
  obtain ⟨x,y,z⟩ := u
  cases x <;> cases y <;> cases z <;> decide

theorem signature_support (ws : List LocalAtom) (a : Address) :
    countOn cube (signature ws a) ≤ ws.length := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
    have b := count_xor cube (fun t => decide (observe w a = t)) (signature ws a)
    rw [count_point] at b
    exact Nat.le_trans b (by simp only [List.length_cons]; omega)

def hit (ws : List LocalAtom) (a : Address) : Bool := cube.any (signature ws a)

theorem in_cube (t : Point) : t ∈ cube := by
  obtain ⟨x,y,z⟩ := t
  cases x <;> cases y <;> cases z <;> decide

theorem hit_iff (ws : List LocalAtom) (a : Address) :
    hit ws a = true ↔ ∃ t, signature ws a t = true := by
  simp [hit, List.any_eq_true, in_cube]

theorem hit_iff_different (xs ys : List LocalAtom) (a : Address) :
    hit (xs ++ ys) a = true ↔ ∃ t, signature xs a t ≠ signature ys a t := by
  rw [hit_iff]
  apply exists_congr
  intro t
  simp only [signature, parity_append]
  cases parity _ xs <;> cases parity _ ys <;> decide

/-- A difference supported on fewer than eight cube points contains a full line of bad addresses. -/
theorem bad_address_line (ws : List LocalAtom) (a : Address) (short : ws.length < 8)
    (h : hit ws a = true) : ∃ d, ∀ s, hit ws (replaceAt d a s) = true := by
  obtain ⟨t,ht⟩ := (hit_iff ws a).mp h
  have ex : ∃ d p, marginal (signature ws a) d p = true := by
    let pairs : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
    have memD (d : Slot) : d ∈ slots := by cases d <;> decide
    have memP (p : Bool × Bool) : p ∈ pairs := by
      obtain ⟨i,j⟩ := p
      cases i <;> cases j <;> decide
    have found : (slots.any fun d => pairs.any (marginal (signature ws a) d)) = true ↔
        ∃ d p, marginal (signature ws a) d p = true := by
      simp [List.any_eq_true, memD, memP]
    cases yes : (slots.any fun d => pairs.any (marginal (signature ws a) d)) with
    | true => exact found.mp yes
    | false =>
      have no (h : ∃ d p, marginal (signature ws a) d p = true) : False := by
        have both := found.mpr h
        rw [yes] at both
        contradiction
      have vanishes : ∀ d p, marginal (signature ws a) d p = false := by
        intro d p
        cases e : marginal (signature ws a) d p with
        | false => rfl
        | true => exact False.elim (no ⟨d,p,e⟩)
      have all := nonempty_zero_marginals_full _ vanishes t ht
      have eq : signature ws a = fun _ => true := funext all
      have small := signature_support ws a
      rw [eq] at small
      have eight : countOn cube (fun _ => true) = 8 := by decide
      rw [eight] at small
      exact False.elim ((Nat.not_lt_of_ge small) short)
  obtain ⟨d,p,hp⟩ := ex
  refine ⟨d, fun s => ?_⟩
  have b := (marginal_persists ws a d p s).trans hp
  change (_ ^^ _) = true at b
  apply (hit_iff _ _).mpr
  cases e : signature ws (replaceAt d a s) (insertAt d p false) with
  | true => exact ⟨_,e⟩
  | false =>
    refine ⟨insertAt d p true, ?_⟩
    simpa [e] using b

private theorem count_mono (xs : List α) (f g : α → Bool) (h : ∀ x, f x = true → g x = true) :
    countOn xs f ≤ countOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    by_cases hx : f x = true
    · simpa [countOn, List.filter_cons, hx, h x hx] using ih
    · cases hg : g x <;> simp_all [countOn, List.filter_cons] <;> omega

private theorem line_count (d : Slot) (a : Address) :
    countOn addresses (fun b => decide (dropSlot d b = dropSlot d a)) = 3 := by
  obtain ⟨x,y,z⟩ := a
  cases d <;> cases x <;> cases y <;> cases z <;> decide

private theorem reconstruct (d : Slot) (a b : Address) (h : dropSlot d b = dropSlot d a) :
    replaceAt d a (lookup b d) = b := by
  obtain ⟨x,y,z⟩ := b
  cases d <;> simp_all [dropSlot, replaceAt, insertAt, lookup]

/-- Counts all 27 hidden choices, including when the same physical clause is asked in each copy. -/
theorem three_bad_addresses (left right : List LocalAtom) (hl : left.length ≤ 3)
    (hr : right.length ≤ 3) (neq : ∃ a t, signature left a t ≠ signature right a t) :
    3 ≤ countOn addresses (hit (left ++ right)) := by
  obtain ⟨a,t,ht⟩ := neq
  have short : (left ++ right).length < 8 := by simp; omega
  obtain ⟨d,hd⟩ := bad_address_line (left ++ right) a short ((hit_iff_different _ _ _).mpr ⟨t,ht⟩)
  rw [← line_count d a]
  apply count_mono
  intro b hb
  have same := reconstruct d a b (of_decide_eq_true hb)
  rw [← same]
  exact hd _

end ThreeDevice

