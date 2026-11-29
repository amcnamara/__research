import FiveRowLoss
import SeparatedBankPrice

/-! Score both orientations of a shared exterior word at independently optimized signed pivots. -/
namespace OppositeBankVerifier
open FiveRow

abbrev Pair (n : Nat) := Literal (Fin n) × Literal (Fin n)

structure Star (n : Nat) where
  positive : List (Pair n)
  negative : List (Pair n)
  positive_size : positive.length = 15
  negative_size : negative.length = 15

def flip (x : Fin n → Bool) (v : Fin n) := !(x v)
def equalPair (x : Fin n → Bool) (e : Pair n) := e.1.truth x == e.2.truth x
def falsePair (x : Fin n → Bool) (e : Pair n) := !(e.1.truth x || e.2.truth x)
def zeros (x : Fin n → Bool) (b : List (Pair n)) := b.countP (falsePair x)
def equals (x : Fin n → Bool) (b : List (Pair n)) := b.countP (equalPair x)

private theorem flip_lit (l : Literal (Fin n)) (x : Fin n → Bool) :
    l.truth (flip x) = !(l.truth x) := by
  cases l with
  | mk v s => cases s <;> simp [Literal.truth, flip]

private theorem count_bits (a b : Bool) :
    (if !(a || b) then 1 else 0) + (if !(!a || !b) then 1 else 0) =
      (if a == b then 1 else 0) := by cases a <;> cases b <;> decide

theorem zeros_both (x : Fin n → Bool) (b : List (Pair n)) :
    zeros x b + zeros (flip x) b = equals x b := by
  induction b with
  | nil => rfl
  | cons e b ih =>
    simp only [zeros, equals] at *
    simp only [List.countP_cons, falsePair, equalPair, flip_lit]
    have hh := count_bits (e.1.truth x) (e.2.truth x)
    omega

def count (i j : Nat) := i*j+(15-i)*(15-j)

/-- Opposite pivot signs request different raw bits precisely when both pairs
have equal truths, or both have unequal truths. -/
def request (negative : Bool) (x : Fin n → Bool) (e : Pair n) :=
  xor negative (equalPair x e)

def comparisons (s : Star n) (x : Fin n → Bool) :=
  (SeparatedBankPrice.pairs s.positive s.negative).countP
    (fun z => request false x z.1 != request true x z.2)

private theorem split_count (b : List α) (f g : α → Bool)
    (disjoint : ∀ v, (f v && g v) = false) :
    b.countP (fun v => f v || g v) = b.countP f + b.countP g := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have h := disjoint a
    simp only [List.countP_cons,ih]
    cases hf : f a <;> cases hg : g a <;> simp_all <;> omega

private theorem neg_count (b : List α) (f : α → Bool) :
    b.countP (fun a => !(f a)) = b.length-b.countP f := by
  have both : b.countP (fun a => !(f a)) + b.countP f = b.length := by
    induction b with
    | nil => rfl
    | cons a b ih =>
      simp only [List.countP_cons, List.length_cons]
      cases f a <;> simp_all <;> omega
  omega

theorem comparisons_formula (s : Star n) (x : Fin n → Bool) :
    comparisons s x = count (equals x s.positive) (equals x s.negative) := by
  let f := equalPair x
  let g := fun a => !(f a)
  let yes := fun (p : Pair n × Pair n) => f p.1 && f p.2
  let no := fun (p : Pair n × Pair n) => g p.1 && g p.2
  have eqf : (fun (z : Pair n × Pair n) => request false x z.1 != request true x z.2) =
      fun z => yes z || no z := by
    funext z
    simp only [request,yes,no,g,f]
    cases equalPair x z.1 <;> cases equalPair x z.2 <;> rfl
  have sep (p : Pair n × Pair n) : (yes p && no p) = false := by
    simp only [yes,no,g]
    cases f p.1 <;> cases f p.2 <;> rfl
  rw [comparisons, eqf, split_count _ yes no sep]
  change ((SeparatedBankPrice.pairs _ _).countP (fun z => f z.1 && f z.2)) +
    ((SeparatedBankPrice.pairs _ _).countP (fun z => g z.1 && g z.2)) = _
  rw [SeparatedBankPrice.pairHits _ _ f f, SeparatedBankPrice.pairHits _ _ g g]
  simp only [g, neg_count, s.positive_size, s.negative_size, equals, count, f]

def chosen (s : Star n) (x : Fin n → Bool) := decide (zeros x s.negative < zeros x s.positive)
def localScore (s : Star n) (x : Fin n → Bool) := min (zeros x s.positive) (zeros x s.negative)

theorem local_both (s : Star n) (x : Fin n → Bool) :
    localScore s x + localScore s (flip x) ≤ min (equals x s.positive) (equals x s.negative) := by
  have hp := zeros_both x s.positive
  have hn := zeros_both x s.negative
  simp only [localScore]
  omega

def exteriorLiteral (P : Nat) (v : Literal (Fin n)) : Literal (Fin (P+n)) :=
  ⟨Fin.natAdd P v.site, v.negative⟩

def row (p : Fin P) (negative : Bool) (e : Pair n) : Row (Fin (P+n)) :=
  ⟨⟨Fin.castAdd n p,negative⟩, exteriorLiteral P e.1, exteriorLiteral P e.2⟩

def word (ss : Fin P → Star n) (x : Fin n → Bool) (v : Fin (P+n)) : Bool :=
  if h : v.val < P then chosen (ss ⟨v.val,h⟩) x else x ⟨v.val-P, by omega⟩

private theorem at_pivot (ss : Fin P → Star n) (x : Fin n → Bool) (p : Fin P) :
    word ss x (Fin.castAdd n p) = chosen (ss p) x := by simp [word, p.isLt]

private theorem at_exterior (ss : Fin P → Star n) (x : Fin n → Bool) (v : Literal (Fin n)) :
    (exteriorLiteral P v).truth (word ss x) = v.truth x := by
  cases v with
  | mk a s =>
    have outside : ¬ P + a.val < P := by omega
    simp [exteriorLiteral, Literal.truth, word, Fin.natAdd, outside, Nat.add_sub_cancel_left]

private theorem prepend_bits (k : Nat) (neg pivot a b : Bool) :
    miss ((if neg then !pivot else pivot) || a || b) + (if pivot == neg then k else 0) =
      if pivot == neg then k + (if !(a || b) then 1 else 0) else 0 := by
  cases neg <;> cases pivot <;> cases a <;> cases b <;> simp [miss, Nat.add_comm]

private theorem loss_bank (ss : Fin P → Star n) (x : Fin n → Bool) (p : Fin P)
    (neg : Bool) (bank : List (Pair n)) :
    loss (word ss x) (bank.map (row p neg)) =
      if chosen (ss p) x == neg then zeros x bank else 0 := by
  induction bank with
  | nil => simp [loss, zeros]
  | cons e es ih =>
    simp only [List.map_cons, loss, ih, zeros, List.countP_cons, Row.loss, row, falsePair]
    rw [at_exterior, at_exterior]
    change miss ((if neg then !(word ss x (Fin.castAdd n p)) else word ss x (Fin.castAdd n p)) ||
      e.1.truth x || e.2.truth x) + _ = _
    rw [at_pivot]
    exact prepend_bits _ neg (chosen (ss p) x) (e.1.truth x) (e.2.truth x)

def starRows (ss : Fin P → Star n) (p : Fin P) :=
  (ss p).positive.map (row p false) ++ (ss p).negative.map (row p true)

theorem star_score (ss : Fin P → Star n) (x : Fin n → Bool) (p : Fin P) :
    loss (word ss x) (starRows ss p) = localScore (ss p) x := by
  rw [starRows, loss_append, loss_bank, loss_bank]
  simp only [chosen,localScore]
  by_cases h : zeros x (ss p).negative < zeros x (ss p).positive
  · simp [h, Nat.min_eq_right (by omega : zeros x (ss p).negative ≤ zeros x (ss p).positive)]
  · simp [h, Nat.min_eq_left (by omega : zeros x (ss p).positive ≤ zeros x (ss p).negative)]

def source (ss : Fin P → Star n) := (List.finRange P).flatMap (starRows ss)

def total (f : Fin P → Nat) := ((List.finRange P).map f).sum

private theorem sum_blocks (ss : Fin P → Star n) (x : Fin n → Bool) (ps : List (Fin P)) :
    loss (word ss x) (ps.flatMap (starRows ss)) = (ps.map (fun p => localScore (ss p) x)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [loss_append,star_score,ih]

theorem original_score (ss : Fin P → Star n) (x : Fin n → Bool) :
    loss (word ss x) (source ss) = total (fun p => localScore (ss p) x) :=
  sum_blocks ss x _

end OppositeBankVerifier

