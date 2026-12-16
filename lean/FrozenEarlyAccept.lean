/-!
Guarded substitution on local Boolean proof lines. The source and
target valuations below range over ALL assignments, not just actual
executions. In particular the output-one guard need not hold at the
real evaluation. Uniformity and size of the gate substitutions are
separate conditions on the machine construction.
-/

namespace FrozenEarlyAccept

variable {X Y I J : Type} {n : Nat}

/-- Repeated parents allow single or double implications. For a tautology
any source equation will do. Leaves may use a consequence of one axiom,
which can be expanded into two ordinary indexed lines. -/
def Local (eqn : I → X → Prop) (line : Fin n → X → Prop) : Prop :=
  ∀ t, (∃ i, ∀ x, eqn i x → line t x) ∨
    (∃ a b c, a < t ∧ b < t ∧ c < t ∧
      ∀ x, line a x → line b x → line c x → line t x)

theorem sound {eqn : I → X → Prop} {line : Fin n → X → Prop}
    (valid : Local eqn line) (x : X) (actual : ∀ i, eqn i x) (t : Fin n) :
    line t x := by
  refine (measure (fun t : Fin n => t.val)).wf.induction (C := fun j => line j x) t ?_
  intro t ih
  rcases valid t with ⟨i, leaf⟩ | ⟨a,b,c,ha,hb,hc,join⟩
  · exact leaf x (actual i)
  · exact join x (ih a ha) (ih b hb) (ih c hc)

def guarded (one : X → Prop) (subst : X → Y) (line : Fin n → Y → Prop) :
    Fin n → X → Prop := fun t x => one x → line t (subst x)

theorem pullback {source : I → X → Prop} {target : J → Y → Prop}
    {line : Fin n → Y → Prop} {one : X → Prop} {subst : X → Y}
    (valid : Local target line)
    (leafMap : ∀ j, ∃ i, ∀ x, source i x → one x → target j (subst x)) :
    Local source (guarded one subst line) := by
  intro t
  rcases valid t with ⟨j, leaf⟩ | ⟨a,b,c,ha,hb,hc,join⟩
  · obtain ⟨i, h⟩ := leafMap j
    exact Or.inl ⟨i, fun x base guard => leaf _ (h x base guard)⟩
  · exact Or.inr ⟨a,b,c,ha,hb,hc,fun x p q r guard =>
      join (subst x) (p guard) (q guard) (r guard)⟩

theorem denies {line : Fin n → Y → Prop} {one : X → Prop} {subst : X → Y}
    {accept : Y → Prop} (last : Fin n)
    (reject : ∀ y, line last y → ¬ accept y)
    (early : ∀ x, one x → accept (subst x)) :
    ∀ x, guarded one subst line last x → ¬ one x :=
  fun x proof guard => reject _ (proof guard) (early x guard)

#print axioms sound
#print axioms pullback
#print axioms denies
end FrozenEarlyAccept

/-!
A concrete closed scan. Each argument is selected by a left-to-right
chain of multiplexers. The destination of every update is public.
The suffix may run any fixed sequence of addressed binary updates.
When the early exit is armed its registers must hold, but even the
unused arithmetic outputs have their gate equations checked.
-/
namespace FrozenEarlyAccept.Scan

structure Source (n : Nat) where
  arg : Fin n → Bool → Option (Fin n)
  earlier : ∀ i p j, arg i p = some j → j < i
  rule : Fin n → Bool → Bool → Bool
  last : Fin n

structure Tail (n w s : Nat) where
  addr : Fin w → Option (Fin n)
  left : Fin s → Fin w
  right : Fin s → Fin w
  dest : Fin s → Fin w
  rule : Fin s → Bool → Bool → Bool
  out : Fin w

structure Run (n w s : Nat) where
  mem : Fin (n+1) → Fin n → Bool
  scan : Fin n → Bool → Fin (n+1) → Bool
  alu : Fin n → Bool
  early : Bool
  data : Fin (s+1) → Fin w → Bool
  made : Fin s → Bool
  out : Bool

inductive Ax (n w s : Nat) where
  | clear (j : Fin n)
  | write (i j : Fin n)
  | reset (i : Fin n) (p : Bool)
  | step (i : Fin n) (p : Bool) (j : Fin n)
  | finish (i : Fin n)
  | enter
  | start (j : Fin w)
  | compute (t : Fin s)
  | hold (t : Fin s) (j : Fin w)
  | endBit

variable {n w s : Nat} (g : Source n) (c : Tail n w s)

def pick (x : Fin n → Bool) : Option (Fin n) → Bool
  | none => false
  | some j => x j

def srcEq (i : Fin n) (x : Fin n → Bool) : Prop :=
  x i = g.rule i (pick x (g.arg i false)) (pick x (g.arg i true))

def cell (t : Fin s) (regs : Fin w → Bool) : Bool :=
  c.rule t (regs (c.left t)) (regs (c.right t))

def update (armed : Bool) (t : Fin s) (regs : Fin w → Bool) (value : Bool)
    (j : Fin w) : Bool :=
  if armed then regs j else if j = c.dest t then value else regs j

def target : Ax n w s → Run n w s → Prop
  | .clear j, v => v.mem 0 j = false
  | .write i j, v =>
    v.mem i.succ j = if i = j then v.alu i else v.mem i.castSucc j
  | .reset i p, v => v.scan i p 0 = false
  | .step i p j, v =>
    v.scan i p j.succ =
      if g.arg i p = some j then v.mem i.castSucc j else v.scan i p j.castSucc
  | .finish i, v =>
    v.alu i = g.rule i (v.scan i false (Fin.last n)) (v.scan i true (Fin.last n))
  | .enter, v => v.early = v.mem (Fin.last n) g.last
  | .start j, v => v.data 0 j = pick (v.mem (Fin.last n)) (c.addr j)
  | .compute t, v => v.made t = cell c t (v.data t.castSucc)
  | .hold t j, v =>
    v.data t.succ j = update c v.early t (v.data t.castSucc) (v.made t) j
  | .endBit, v => v.out = (v.early || v.data (Fin.last s) c.out)

def filled (x : Fin n → Bool) (t : Fin (n+1)) (j : Fin n) : Bool :=
  if j.val < t.val then x j else false

theorem filledLast (x : Fin n → Bool) : filled x (Fin.last n) = x := by
  funext j
  exact if_pos j.isLt

theorem filledNext (x : Fin n → Bool) (i j : Fin n) :
    filled x i.succ j = if i = j then x i else filled x i.castSucc j := by
  unfold filled
  by_cases eq : i = j
  · subst j
    simp
  · rw [if_neg eq]
    have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
    change (if j.val < i.val + 1 then x j else false) = if j.val < i.val then x j else false
    by_cases h : j.val < i.val
    · rw [if_pos (show j.val < i.val+1 by omega), if_pos h]
    · rw [if_neg (show ¬ j.val < i.val+1 by omega), if_neg h]

theorem scanStep (x : Fin n → Bool) (i : Fin n) (p : Bool) (j : Fin n) :
    pick (filled x j.succ) (g.arg i p) =
      if g.arg i p = some j then filled x i.castSucc j
      else pick (filled x j.castSucc) (g.arg i p) := by
  cases he : g.arg i p with
  | none => simp [pick]
  | some b =>
    by_cases hb : b = j
    · subst b
      have hi : j.val < i.val := g.earlier i p j he
      simp [pick, filled, hi]
    · simp [pick, filledNext, hb, Ne.symm hb]

def regs (armed : Bool) (x : Fin n → Bool) : Fin (s+1) → Fin w → Bool :=
  Fin.induction (motive := fun _ => Fin w → Bool)
    (fun j => pick x (c.addr j))
    (fun t prev => update c armed t prev (cell c t prev))

theorem frozen (x : Fin n → Bool) (t : Fin (s+1)) :
    regs c true x t = fun j => pick x (c.addr j) := by
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih =>
    unfold regs at *
    rw [Fin.induction_succ]
    exact ih

def model (armed : Bool) (x : Fin n → Bool) : Run n w s where
  mem := filled x
  scan := fun i p t => pick (filled x t) (g.arg i p)
  alu := x
  early := armed
  data := regs c armed x
  made := fun t => cell c t (regs c armed x t.castSucc)
  out := armed || regs c armed x (Fin.last s) c.out

def sourceFor : Ax n w s → Fin n
  | .finish i => i
  | _ => g.last

/-- Uniformly in the suffix, and locally on the required gate only. -/
theorem leaf (armed : Bool) (a : Ax n w s) (x : Fin n → Bool)
    (hx : srcEq g (sourceFor g a) x) (guard : armed = x g.last) :
    target g c a (model g c armed x) := by
  cases a with
  | clear j => simp [target, model, filled]
  | write i j => exact filledNext x i j
  | reset i p => cases h : g.arg i p <;> simp [target, model, h, pick, filled]
  | step i p j => exact scanStep g x i p j
  | finish i =>
    simp only [target, model, filledLast]
    exact hx
  | enter => simp [target, model, filledLast, guard]
  | start j => simp only [target, model, filledLast]; rfl
  | compute t => rfl
  | hold t j =>
    simp only [target, model, regs, Fin.induction_succ]
  | endBit => rfl

theorem honest (x : Fin n → Bool) (legal : ∀ i, srcEq g i x) (a : Ax n w s) :
    target g c a (model g c (x g.last) x) :=
  leaf g c _ a x (legal _) rfl

/-- Pull back a local proof of rejection, without selecting a satisfying
source assignment. The same last assertion entails source rejection. -/
theorem transfer {l : Nat} {line : Fin l → Run n w s → Prop} (last : Fin l)
    (valid : Local (target g c) line)
    (reject : ∀ v, line last v → ¬ v.out = true) :
    let back := guarded (fun x => x g.last = true) (model g c true) line
    Local (srcEq g) back ∧ ∀ x, back last x → ¬ x g.last = true := by
  refine ⟨pullback valid ?_, denies last reject ?_⟩
  · exact fun a => ⟨sourceFor g a, fun x h guard => leaf g c true a x h guard.symm⟩
  · intros; rfl

#print axioms frozen
#print axioms honest
#print axioms transfer

/-- The equations themselves force the same source, early decision,
and data, even when the suffix is active. -/
theorem recover (v : Run n w s) (h : ∀ a, target g c a v) :
    (∀ i, srcEq g i v.alu) ∧ v.early = v.alu g.last ∧
      v.data = regs c (v.alu g.last) v.alu ∧
      v.out = (v.alu g.last || regs c (v.alu g.last) v.alu (Fin.last s) c.out) := by
  have mem : ∀ t, v.mem t = filled v.alu t := by
    intro t
    induction t using Fin.induction with
    | zero =>
      funext j
      have hj := h (.clear j)
      simpa [target, filled] using hj
    | succ i ih =>
      funext j
      have hj := h (.write i j)
      rw [filledNext]
      simpa only [target, ih] using hj
  have scan : ∀ i p t, v.scan i p t = pick (filled v.alu t) (g.arg i p) := by
    intro i p t
    induction t using Fin.induction with
    | zero =>
      have hj := h (.reset i p)
      cases he : g.arg i p <;> simpa [target, pick, filled] using hj
    | succ j ih =>
      rw [scanStep]
      simpa only [target, mem, ih] using h (.step i p j)
  have enter : v.early = v.alu g.last := by
    simpa only [target, mem, filledLast] using h .enter
  have data : v.data = regs c (v.alu g.last) v.alu := by
    funext t
    induction t using Fin.induction with
    | zero =>
      funext j
      simpa only [target, mem, filledLast] using h (.start j)
    | succ i ih =>
      funext j
      have step := h (.compute i)
      simp only [target] at step
      have hold := h (.hold i j)
      simp only [target, step, ih, enter, regs, Fin.induction_succ] at hold ⊢
      exact hold
  refine ⟨?_, enter, data, ?_⟩
  · intro i
    simpa only [target, scan, filledLast] using h (.finish i)
  · simpa only [target, enter, data] using h .endBit

def atGate (i : Fin n) (state : Fin n → Bool) : Bool :=
  g.rule i (pick state (g.arg i false)) (pick state (g.arg i true))

def tape : Fin (n+1) → Fin n → Bool :=
  Fin.induction (motive := fun _ => Fin n → Bool) (fun _ => false)
    (fun i prev j => if i = j then atGate g i prev else prev j)

def values (i : Fin n) := atGate g i (tape g i.castSucc)

theorem tapeFilled (t : Fin (n+1)) : tape g t = filled (values g) t := by
  induction t using Fin.induction with
  | zero =>
    funext j
    simp [tape, filled, Fin.induction_zero]
  | succ i ih =>
    funext j
    rw [filledNext, ← ih]
    simp only [tape, Fin.induction_succ, values]

theorem operand (i : Fin n) (p : Bool) :
    pick (tape g i.castSucc) (g.arg i p) = pick (values g) (g.arg i p) := by
  rw [tapeFilled]
  cases he : g.arg i p with
  | none => rfl
  | some j =>
    have hi : j.val < i.val := g.earlier i p j he
    simp [pick, filled, hi]

theorem valuesLegal (i : Fin n) : srcEq g i (values g) := by
  unfold srcEq
  rw [← operand g i false, ← operand g i true]
  rfl

theorem unique (x : Fin n → Bool) (legal : ∀ i, srcEq g i x) : x = values g := by
  funext i
  refine (measure (fun j : Fin n => j.val)).wf.induction
    (C := fun j => x j = values g j) i ?_
  intro j ih
  have arg : ∀ p, pick x (g.arg j p) = pick (values g) (g.arg j p) := by
    intro p
    cases he : g.arg j p with
    | none => rfl
    | some b => exact ih b (g.earlier j p b he)
  have hx := legal j
  unfold srcEq at hx
  rw [arg false, arg true] at hx
  exact hx.trans (valuesLegal g j).symm

/-- No hypothetical source solution is required for either branch. -/
theorem verdict :
    (∃ v, ∀ a, target g c a v) ∧
    ∀ v, (∀ a, target g c a v) →
      v.out = (values g g.last || regs c (values g g.last) (values g) (Fin.last s) c.out) := by
  refine ⟨⟨_, honest g c (values g) (valuesLegal g)⟩, ?_⟩
  intro v h
  obtain ⟨legal, _, _, out⟩ := recover g c v h
  rwa [unique g v.alu legal] at out

#print axioms recover
#print axioms verdict

end FrozenEarlyAccept.Scan
