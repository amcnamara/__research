import PhysicalPnp.BinarySATWindows
import PhysicalPnp.BinarySATGrammar

/-! A finite program for the framed binary SAT format. It scans the mask,
enumerates marked signs, and compares their little-endian names directly.
Missing high digits contribute zero, even on noncanonical encodings. -/
namespace PhysicalPnp.BinarySATProgram

open BinarySATGrammar
open BinarySATWindows (Stride window)

inductive Reg | origin | cert | a | am | b | bm | left | right deriving Fintype, DecidableEq
inductive Mode
  | seek | grammar (q : State) | outer (good : Bool) | inner (good sign : Bool) | names (good sign : Bool)
  deriving Fintype
inductive Edit | seek | start | outerInit | innerInit | advA | advB | namesInit | digits (l r : Bool)

structure Snap (T : Type) where
  origin : T
  cert : T
  a : T
  am : T
  b : T
  bm : T
  left : T
  right : T

def Snap.view (s : Snap T) : Reg → T
  | .origin => s.origin | .cert => s.cert | .a => s.a | .am => s.am
  | .b => s.b | .bm => s.bm | .left => s.left | .right => s.right

abbrev Memory := Snap (List Mark)
def Snap.names (s : Snap T) (l r : T) := {s with left := l, right := r}

def applyEdit (s : Memory) : Edit → Memory
  | .seek => {s with cert := s.cert.tail}
  | .start => {s with cert := s.cert.tail, a := s.origin, am := s.cert.tail}
  | .outerInit => {s with a := s.origin, am := s.cert}
  | .innerInit => {s with b := s.origin, bm := s.cert}
  | .advA => {s with a := s.a.tail, am := s.am.tail}
  | .advB => {s with b := s.b.tail, bm := s.bm.tail}
  | .namesInit => s.names s.a.tail s.b.tail
  | .digits l r => s.names (if l then s.left.tail.tail else s.left) (if r then s.right.tail.tail else s.right)

def edit : Edit → BinarySATWindows.Change Reg
  | .seek, .cert => (.cert,.one)
  | .start, .cert | .start, .am => (.cert,.one)
  | .start, .a | .outerInit, .a | .innerInit, .b => (.origin,.stay)
  | .outerInit, .am | .innerInit, .bm => (.cert,.stay)
  | .advA, .a => (.a,.one) | .advA, .am => (.am,.one)
  | .advB, .b => (.b,.one) | .advB, .bm => (.bm,.one)
  | .namesInit, .left => (.a,.one) | .namesInit, .right => (.b,.one)
  | .digits l _, .left => (.left, if l then .two else .stay)
  | .digits _ r, .right => (.right, if r then .two else .stay)
  | _, i => (i,.stay)

theorem edit_eq (s : Memory) (e : Edit) :
    BinarySATWindows.update (edit e) s.view = (applyEdit s e).view := by
  funext i
  cases e <;> cases i <;> first | rfl | (rename_i l r; cases l <;> cases r <;> rfl)

def piece : Mark × Mark → Option Bool
  | (.bit true,.bit b) => some b
  | _ => none

def act : Mode → (Reg → Mark × Mark) → Bool ⊕ Mode × Edit
  | .seek, h => match (h .cert).1 with
    | .bit _ => .inr (.seek,.seek)
    | .delimiter => .inr (.grammar .top,.start)
    | .blank => .inl false
  | .grammar q, h => match (h .a).1, (h .am).1 with
    | .bit v,.bit f => .inr (.grammar (step q v f),.advA)
    | .delimiter,.blank => if q=.done then .inr (.outer true,.outerInit) else .inl false
    | _,_ => .inl false
  | .outer g, h => match (h .a).1,(h .am).1 with
    | .bit v,.bit true => .inr (.inner g v,.innerInit)
    | .bit _,.bit false => .inr (.outer g,.advA)
    | _,_ => .inl g
  | .inner g a, h => match (h .b).1,(h .bm).1 with
    | .bit b,.bit f => if f && (a != b) then .inr (.names g a,.namesInit) else .inr (.inner g a,.advB)
    | _,_ => .inr (.outer g,.advA)
  | .names g a, h =>
    let l := piece (h .left)
    let r := piece (h .right)
    if l.isNone && r.isNone then .inr (.inner false a,.advB)
    else if l.getD false != r.getD false then .inr (.inner g a,.advB)
    else .inr (.names g a,.digits l.isSome r.isSome)

def program : BinarySATWindows.Program Reg Mode where
  start := .seek
  act q h := match act q h with
    | .inl b => .stop b
    | .inr (n,e) => .next n (edit e)

inductive Path : Mode → Memory → ℕ → Mode → Memory → Prop where
  | nil (q s) : Path q s 0 q s
  | step {q s u f t last dest} : act q (window ∘ s.view) = .inr (u,f) →
      Path u (applyEdit s f) t last dest → Path q s (t+1) last dest

theorem Path.single {q s u f} (action : act q (window ∘ s.view) = .inr (u,f)) :
    Path q s 1 u (applyEdit s f) := .step action (.nil ..)

theorem Path.append {q s t k a u e z} (first : Path q s t k a) (second : Path k a u e z) :
    Path q s (t+u) e z := by
  induction first with
  | nil => simpa using second
  | @step _ _ _ _ t _ _ h _ ih => rw [show t+1+u=(t+u)+1 by omega]; exact .step h (ih second)

theorem Path.finish {q s t k a u b} (first : Path q s t k a) (last : BinarySATWindows.Runs program k a.view u b) :
    BinarySATWindows.Runs program q s.view (t+u) b := by
  induction first with
  | nil => simpa using last
  | @step q s n f t _ _ h _ ih =>
    rw [show t+1+u=(t+u)+1 by omega]
    apply BinarySATWindows.Runs.next (f := edit f) (q' := n)
    · simp [program,h]
    · rw [edit_eq]; exact ih last

def fields (x : Word) (pad : List Mark) := x.map Mark.bit ++ .delimiter :: pad
def word (w : Word) := w.map Mark.bit

@[simp] theorem fields_nil (p : List Mark) : fields [] p = .delimiter::p := rfl
@[simp] theorem fields_cons (b : Bool) (x : Word) (p : List Mark) : fields (b::x) p = .bit b :: fields x p := rfl
@[simp] theorem word_cons (b : Bool) (x : Word) : word (b::x) = .bit b :: word x := rfl
@[simp] theorem word_nil : word [] = [] := rfl

def firstDigit : Word → Option Bool | true::b::_ => some b | _ => none
def rest (x : Word) := if (firstDigit x).isSome then x.drop 2 else x

theorem piece_fields (x : Word) (p : List Mark) : piece (window (fields x p)) = firstDigit x := by
  rcases x with _|⟨(_|_),(_|⟨_,_⟩)⟩ <;> rfl

theorem rest_fields (x : Word) (p : List Mark) :
    (if (firstDigit x).isSome then (fields x p).tail.tail else fields x p) = fields (rest x) p := by
  rcases x with _|⟨(_|_),(_|⟨_,_⟩)⟩ <;> rfl

theorem address_stop {x : Word} (h : firstDigit x = none) : address x = 0 := by
  rcases x with _|⟨(_|_),(_|⟨_,_⟩)⟩ <;> first | rfl | contradiction

theorem address_bit (x : Word) :
    address x = Nat.bit ((firstDigit x).getD false) (address (rest x)) := by
  rcases x with _|⟨(_|_),(_|⟨_,_⟩)⟩ <;> rfl

theorem rest_le (x : Word) : (rest x).length ≤ x.length := by
  unfold rest; split <;> simp

theorem rest_lt {x : Word} (h : (firstDigit x).isSome) : (rest x).length < x.length := by
  rcases x with _|⟨(_|_),(_|⟨_,_⟩)⟩ <;> first | contradiction | (simp [rest, firstDigit]; omega)

private theorem parts (a b : Bool) (m n : ℕ) : Nat.bit a m = Nat.bit b n ↔ a=b ∧ m=n := by
  cases a <;> cases b <;> simp [Nat.bit] <;> omega

private theorem names_act (s : Memory) (g a : Bool) (l r : Word) (pad : List Mark) :
    act (.names g a) (window ∘ (s.names (fields l pad) (fields r pad)).view) =
      if (firstDigit l).isNone && (firstDigit r).isNone then .inr (.inner false a,.advB)
      else if (firstDigit l).getD false != (firstDigit r).getD false then .inr (.inner g a,.advB)
      else .inr (.names g a,.digits (firstDigit l).isSome (firstDigit r).isSome) := by
  simp only [act, Function.comp_apply, Snap.view, Snap.names, piece_fields]

/-- Comparison takes at most one instruction per remaining source bit plus one.
Two zero-padded names can have different encodings and the same numeric label. -/
theorem names (s : Memory) (g a : Bool) (l r : Word) (pad : List Mark) :
    ∃ t ≤ l.length+r.length+1, ∃ u v, Path (.names g a) (s.names (fields l pad) (fields r pad)) t
      (.inner (g && decide (address l ≠ address r)) a) ((applyEdit s .advB).names u v) := by
  generalize size : l.length+r.length = m
  induction m using Nat.strong_induction_on generalizing l r with
  | h m ih =>
    have cmd := names_act s g a l r pad
    by_cases endBoth : ((firstDigit l).isNone && (firstDigit r).isNone) = true
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp endBoth
      have same : address l = address r := (address_stop (Option.isNone_iff_eq_none.mp hl)).trans
        (address_stop (Option.isNone_iff_eq_none.mp hr)).symm
      refine ⟨1,by omega,fields l pad,fields r pad,?_⟩
      simpa [same] using Path.single (q := .names g a) (s := s.names (fields l pad) (fields r pad))
        (by simpa [endBoth] using cmd)
    by_cases dif : (firstDigit l).getD false ≠ (firstDigit r).getD false
    · have ne : address l ≠ address r := by
        rw [address_bit l,address_bit r]; exact fun h => dif ((parts ..).1 h).1
      refine ⟨1,by omega,fields l pad,fields r pad,?_⟩
      simpa [ne] using Path.single (q := .names g a) (s := s.names (fields l pad) (fields r pad))
        (by simpa [endBoth,dif] using cmd)
    have eqD := not_ne_iff.mp dif
    have eq : address l = address r ↔ address (rest l) = address (rest r) := by rw [address_bit l,address_bit r,parts]; simp [eqD]
    have short : (rest l).length + (rest r).length < m := by
      have any : (firstDigit l).isSome ∨ (firstDigit r).isSome := by
        cases hl : firstDigit l <;> cases hr : firstDigit r <;> simp_all
      rcases any with h|h
      · have := rest_lt h; have := rest_le r; omega
      · have := rest_lt h; have := rest_le l; omega
    obtain ⟨t,ht,u,v,endPath⟩ := ih _ short (rest l) (rest r) rfl
    refine ⟨t+1,by omega,u,v,?_⟩
    apply Path.step (u := .names g a) (f := .digits (firstDigit l).isSome (firstDigit r).isSome)
    · simpa [endBoth,eqD] using cmd
    · simpa only [applyEdit, Snap.names, rest_fields, ne_eq, eq] using endPath

end PhysicalPnp.BinarySATProgram
