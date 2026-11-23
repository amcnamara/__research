import PhysicalPnp.BinarySATSweep
import Mathlib.Data.Fintype.Pi

/-! Copyable read-only cursors on one finite word. A simulated instruction
inspects the marked symbols and can copy or advance any fixed finite set of
cursors. Two full single-head sweeps implement each instruction. -/
namespace PhysicalPnp.BinarySATCursors

open BinarySATSweep (visit)

abbrev Update (R : Type) := R → R × Bool
abbrev Streams (R : Type) := R → List Mark

inductive Action (R Q : Type)
  | stop (answer : Bool)
  | next (state : Q) (change : Update R)

structure Program (R Q : Type) where
  start : Q
  act : Q → (R → Mark) → Action R Q

def read (s : Streams R) (r : R) := (s r).headD .blank

def update (f : Update R) (s : Streams R) (r : R) :=
  if (f r).2 then (s (f r).1).tail else s (f r).1

inductive Runs (P : Program R Q) : Q → Streams R → ℕ → Bool → Prop where
  | halt {q s b} : P.act q (read s) = .stop b → Runs P q s 1 b
  | next {q s q' f t b} : P.act q (read s) = .next q' f →
      Runs P q' (update f s) t b → Runs P q s (t+1) b

def raw (x w : Word) := x.map Mark.bit ++ .delimiter :: w.map Mark.bit

private abbrev Cell (R : Type) := Mark × (R → Bool)
private inductive Mode (R Q : Type)
  | boot (first : Bool)
  | readBack (q : Q) (found : R → Mark)
  | writeNew (q : Q) (f : Update R) (previous : R → Bool)


private instance [Fintype R] [DecidableEq R] [Fintype Q] : Fintype (Mode R Q) :=
  Fintype.ofEquiv (Bool ⊕ Q × (R → Mark) ⊕ Q × Update R × (R → Bool))
    ⟨fun | .inl b => .boot b | .inr (.inl (q,f)) => .readBack q f | .inr (.inr (q,f,p)) => .writeNew q f p,
     fun | .boot b => .inl b | .readBack q f => .inr (.inl (q,f)) | .writeNew q f p => .inr (.inr (q,f,p)),
     fun x => by rcases x with _|⟨_,_⟩|⟨_,_,_⟩ <;> rfl, fun x => by cases x <;> rfl⟩

private def plain (m : Mark) : Cell R := (m, fun _ => false)
private def blank (_ : R) : Mark := .blank
private def pick (a : R → Mark) (c : Cell R) (r : R) := if c.2 r then c.1 else a r

private def sweeper (P : Program R Q) : BinarySATSweep.Program (Mode R Q) (Cell R) where
  bit b := plain (.bit b)
  delimiter := plain .delimiter
  start := .boot true
  cell
    | .boot first, c => (.boot false, (c.1, fun _ => first))
    | .readBack q found, c => (.readBack q (pick found c), c)
    | .writeNew q f prev, c => (.writeNew q f c.2, (c.1, fun r => if (f r).2 then prev (f r).1 else c.2 (f r).1))
  turn
    | .boot _ => .inl (.readBack P.start blank)
    | .writeNew q _ _ => .inl (.readBack q blank)
    | .readBack q found => match P.act q found with
      | .stop b => .inr b
      | .next q' f => .inl (.writeNew q' f (fun _ => false))

private def flags (p : R → ℕ) (i : ℕ) (r : R) := decide (p r = i)
private def prev (p : R → ℕ) (i : ℕ) (r : R) := decide (p r+1=i)

private def store (p : R → ℕ) (i : ℕ) : List Mark → List (Cell R)
  | [] => []
  | m::ms => (m,flags p i)::store p (i+1) ms

private theorem boot (P : Program R Q) (xs : List Mark) (i : ℕ) :
    ∃ f, visit (sweeper P).cell (.boot (decide (0=i))) (xs.map plain) =
      (.boot f, store (fun _ => 0) i xs) := by
  induction xs generalizing i with
  | nil => exact ⟨_,rfl⟩
  | cons a xs ih =>
    obtain ⟨f,h⟩ := ih (i+1)
    simp only [Nat.zero_ne_add_one, decide_false] at h
    refine ⟨f,?_⟩
    change ((visit (sweeper P).cell (.boot false) (xs.map plain)).1,
      (a,flags (fun _ => 0) i)::(visit (sweeper P).cell (.boot false) (xs.map plain)).2) = _
    rw [h]; rfl

private def after (p : R → ℕ) (f : Update R) (r : R) := p (f r).1 + if (f r).2 then 1 else 0

private theorem writeNew (P : Program R Q) (q : Q) (f : Update R) (xs : List Mark) (p : R → ℕ) (i : ℕ) :
    ∃ last, visit (sweeper P).cell (.writeNew q f (prev p i)) (store p i xs) =
      (.writeNew q f last, store (after p f) i xs) := by
  induction xs generalizing i with
  | nil => exact ⟨_,rfl⟩
  | cons a xs ih =>
    obtain ⟨last,h⟩ := ih (i+1)
    have old : flags p i = prev p (i+1) := by funext r; simp [flags, prev]
    have new : (fun r => if (f r).2 then prev p i (f r).1 else flags p i (f r).1) = flags (after p f) i := by
      funext r; cases hc : (f r).2 <;> simp [flags, prev, after, hc]
    refine ⟨last,?_⟩
    change ((visit (sweeper P).cell (.writeNew q f (flags p i)) (store p (i+1) xs)).1,
      (a,_)::(visit (sweeper P).cell (.writeNew q f (flags p i)) (store p (i+1) xs)).2) = _
    rw [← old] at h
    rw [h]; exact congrArg (fun bits => (Mode.writeNew q f last,(a,bits)::store (after p f) (i+1) xs)) new

private theorem visit_append (f : S → A → S × A) (q : S) (xs ys : List A) :
    visit f q (xs++ys) = let x := visit f q xs; let y := visit f x.1 ys; (y.1,x.2++y.2) := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih => simp [visit, ih]

private def collect (xs : List Mark) (p : R → ℕ) (i : ℕ) (acc : R → Mark) (r : R) :=
  if i ≤ p r then xs[p r-i]?.getD (acc r) else acc r

private theorem collect_cons (m : Mark) (xs : List Mark) (p : R → ℕ) (i : ℕ) (acc : R → Mark) :
    pick (collect xs p (i+1) acc) (m,flags p i) = collect (m::xs) p i acc := by
  funext r
  by_cases eq : p r=i
  · simp [collect,pick,flags,eq]
  by_cases lt : p r<i
  · simp [collect,pick,flags,eq, show ¬i≤p r by omega, show ¬i+1≤p r by omega]
  have sub : p r-i = (p r-(i+1))+1 := by omega
  simp [collect,pick,flags,eq,show i≤p r by omega,show i+1≤p r by omega,sub]

private theorem readBack (P : Program R Q) (q : Q) (xs : List Mark) (p : R → ℕ) (i : ℕ) (acc : R → Mark) :
    visit (sweeper P).cell (.readBack q acc) (store p i xs).reverse =
      (.readBack q (collect xs p i acc), (store p i xs).reverse) := by
  induction xs generalizing i with
  | nil =>
    have same : collect [] p i acc = acc := by funext r; simp [collect]
    rw [same]; rfl
  | cons m xs ih =>
    rw [store,List.reverse_cons,visit_append,ih]
    exact congrArg (fun found => (Mode.readBack q found, (store p (i+1) xs).reverse ++ [(m,flags p i)]))
      (collect_cons m xs p i acc)

private def tails (xs : List Mark) (p : R → ℕ) (r : R) := xs.drop (p r)

private theorem heads (xs : List Mark) (p : R → ℕ) : collect xs p 0 blank = read (tails xs p) := by
  funext r
  simp [collect, read, tails, List.headD_eq_head?_getD, List.head?_drop, blank]

private theorem advance (xs : List Mark) (p : R → ℕ) (f : Update R) :
    update f (tails xs p) = tails xs (after p f) := by
  funext r
  cases hc : (f r).2 <;> simp [update, tails, after, hc, List.tail_drop]

private theorem simulate (P : Program R Q) (xs : List Mark) (p : R → ℕ) {q : Q} {t : ℕ} {b : Bool}
    (h : Runs P q (tails xs p) t b) :
    BinarySATSweep.Executes (sweeper P) (.readBack q blank) (store p 0 xs).reverse (2*t-1) b := by
  generalize eq : tails xs p = ss at h
  induction h generalizing p with
  | @halt q ss b halt =>
    subst ss
    apply BinarySATSweep.Executes.halt
    rw [readBack, heads]
    simp [sweeper, halt]
  | @next q ss q' f t b action more ih =>
    subst ss
    have pos : 0<t := by cases more <;> omega
    have empty : (fun _ : R => false) = prev p 0 := by funext r; simp [prev]
    obtain ⟨last,done⟩ := writeNew P q' f xs p 0
    rw [show 2*(t+1)-1=(2*t-1+1)+1 by omega]
    apply BinarySATSweep.Executes.next (r := .writeNew q' f (fun _ => false))
    · rw [readBack, heads]
      simp [sweeper, action]
    rw [readBack, List.reverse_reverse, empty]
    apply BinarySATSweep.Executes.next
    · rw [done]; rfl
    rw [done]
    exact ih (after p f) (advance xs p f).symm

noncomputable def machine [Fintype R] [DecidableEq R] [Fintype Q] (P : Program R Q) := BinarySATSweep.machine (sweeper P)

/-- Every finite cursor program uses two full tape scans per instruction,
including initialization and its final halt. Off-end cursors read blank. -/
theorem runs [Fintype R] [DecidableEq R] [Fintype Q] (P : Program R Q) (x w : Word) {t : ℕ} {b : Bool}
    (h : Runs P P.start (fun _ => raw x w) t b) :
    ((machine P).run ((machine P).initial x w) (2*t*(x.length+w.length+2))).control = .halt b := by
  have pos : 0<t := by cases h <;> omega
  apply BinarySATSweep.runs
  obtain ⟨f,init⟩ := boot P (raw x w) 0
  have eq : BinarySATSweep.word (sweeper P) x w = (raw x w).map plain := by
    simp [raw, BinarySATSweep.word, sweeper, List.map_map, Function.comp_def]
  have h' : Runs P P.start (tails (raw x w) (fun _ => 0)) t b := by simpa [tails] using h
  rw [show 2*t=2*t-1+1 by omega, eq]
  have first : visit (sweeper P).cell (sweeper P).start ((raw x w).map plain) =
      (.boot f,store (fun _ => 0) 0 (raw x w)) := init
  apply BinarySATSweep.Executes.next
  · rw [first]; rfl
  · rw [first]; exact simulate P _ _ h'

end PhysicalPnp.BinarySATCursors
