import PhysicalPnp.Machine
import Mathlib.Tactic.Ring

/-! A finite program that emits exactly p(n) increments using nested traversals
of an input of length n. The abstract instruction count is itself a polynomial. -/

namespace PhysicalPnp.ClockProgram

structure Bank (R : Type) where
  out : ℕ
  reg : R → ℕ

inductive Op (R K : Type) where
  | emit (next : K)
  | count (r : R) (body done : K)

def Op.map {R Q P : Type} (f : Q → P) : Op R Q → Op R P
  | .emit q => .emit (f q)
  | .count r b d => .count r (f b) (f d)

def Op.exec {R K : Type} [DecidableEq R] (n : ℕ) (b : Bank R) : Op R K → K × Bank R
  | .emit next => (next, {b with out := b.out+1})
  | .count r body done =>
    if b.reg r = n then (done, {b with reg := Function.update b.reg r 0})
    else (body, {b with reg := Function.update b.reg r (b.reg r+1)})

@[simp] theorem Op.exec_map {R Q P : Type} [DecidableEq R] (n : ℕ) (b : Bank R)
    (op : Op R Q) (f : Q → P) :
    (op.map f).exec n b = (f (op.exec n b).1, (op.exec n b).2) := by
  cases op with
  | emit => rfl
  | count r => by_cases h : b.reg r = n <;> simp [exec, map, h]

/-- A path stops before executing its end label. In particular it never steps
past a return into the continuation of an enclosing loop or sequence. -/
inductive Path {R Q : Type} [DecidableEq R] (code : Q → Op R (Option Q)) (n : ℕ) :
    Option Q → Bank R → ℕ → Option Q → Bank R → Prop where
  | nil (q b) : Path code n q b 0 q b
  | step {q b t last z} :
    Path code n ((code q).exec n b).1 ((code q).exec n b).2 t last z →
      Path code n (some q) b (t+1) last z

theorem Path.append {R Q : Type} [DecidableEq R] {code : Q → Op R (Option Q)}
    {n t u : ℕ} {p q r : Option Q} {b c d : Bank R}
    (first : Path code n p b t q c) (second : Path code n q c u r d) :
    Path code n p b (t+u) r d := by
  induction first with
  | nil => simpa using second
  | @step a b t last z h ih =>
    rw [show (t+1)+u = (t+u)+1 by omega]
    exact .step (ih second)

theorem Path.rename {R Q P : Type} [DecidableEq R] {code : Q → Op R (Option Q)}
    {code' : P → Op R (Option P)} (label : Q → P) (target : Option Q → Option P)
    (entry : ∀ q, target (some q) = some (label q))
    (actions : ∀ q, code' (label q) = (code q).map target)
    {n t : ℕ} {p q : Option Q} {b c : Bank R} (h : Path code n p b t q c) :
    Path code' n (target p) b t (target q) c := by
  induction h with
  | nil => exact .nil _ _
  | @step q b t last z h ih =>
    rw [entry]
    apply Path.step
    simpa only [actions, Op.exec_map] using ih

inductive Script (R : Type) where
  | skip
  | emit
  | seq (a b : Script R)
  | loop (counter : R) (body : Script R)

namespace Script

variable {R : Type}

def Node : Script R → Type
  | .skip => Empty
  | .emit => Unit
  | .seq a b => Node a ⊕ Node b
  | .loop _ b => Option (Node b)

instance nodeFinite : (s : Script R) → Fintype s.Node
  | .skip => inferInstanceAs (Fintype Empty)
  | .emit => inferInstanceAs (Fintype Unit)
  | .seq a b => @instFintypeSum _ _ (nodeFinite a) (nodeFinite b)
  | .loop _ b => letI := nodeFinite b; inferInstanceAs (Fintype (Option (Node b)))

private def first {A B : Type} (second : Option B) : Option A → Option (A ⊕ B)
  | none => second.map Sum.inr
  | some a => some (.inl a)

def start : (s : Script R) → Option s.Node
  | .skip => none
  | .emit => some ()
  | .seq a b => first (start b) (start a)
  | .loop _ _ => some none

def code : (s : Script R) → s.Node → Op R (Option s.Node)
  | .skip, q => nomatch q
  | .emit, _ => .emit none
  | .seq a b, .inl q => (code a q).map (first (start b))
  | .seq _ b, .inr q => (code b q).map (Option.map Sum.inr)
  | .loop r b, none => .count r (some (start b)) none
  | .loop _ b, some q => (code b q).map some

noncomputable def output : Script R → Polynomial ℕ
  | .skip => 0
  | .emit => 1
  | .seq a b => output a + output b
  | .loop _ b => Polynomial.X * output b

noncomputable def ticks : Script R → Polynomial ℕ
  | .skip => 0
  | .emit => 1
  | .seq a b => ticks a + ticks b
  | .loop _ b => Polynomial.X * (ticks b + 1) + 1

def Uses : Script R → R → Prop
  | .skip, _ | .emit, _ => False
  | .seq a b, i => Uses a i ∨ Uses b i
  | .loop r b, i => i = r ∨ Uses b i

def Safe : Script R → Prop
  | .skip | .emit => True
  | .seq a b => Safe a ∧ Safe b
  | .loop r b => Safe b ∧ ¬ Uses b r

/-- Every loop has a counter private to its active body. It returns that
counter to zero before transferring control out of the loop. -/
theorem executes [DecidableEq R] (s : Script R) (safe : s.Safe) (n : ℕ) (b : Bank R)
    (clear : ∀ i, s.Uses i → b.reg i = 0) :
    Path s.code n s.start b (s.ticks.eval n) none {b with out := b.out+s.output.eval n} := by
  induction s generalizing b with
  | skip => simpa [ticks, output, start] using (Path.nil (code := code (.skip : Script R)) (n := n) none b)
  | emit =>
    simpa [ticks, output, start, code, Op.exec] using
      (Path.step (q := ()) (n := n) (b := b) (code := code (.emit : Script R))
        (Path.nil none {b with out := b.out+1}))
  | seq a z ia iz =>
    have h1 := ia safe.1 b (fun i hi => clear i (Or.inl hi))
    have h2 := iz safe.2 {b with out := b.out+a.output.eval n} (fun i hi => clear i (Or.inr hi))
    have left := h1.rename (code' := code (.seq a z)) Sum.inl (first z.start) (fun _ => rfl) (fun _ => rfl)
    have right := h2.rename (code' := code (.seq a z)) Sum.inr (Option.map Sum.inr) (fun _ => rfl) (fun _ => rfl)
    simpa [start, ticks, output, Nat.add_assoc, first] using left.append right
  | loop r body ih =>
    let k := body.ticks.eval n
    let v := body.output.eval n
    let regs (j : ℕ) := Function.update b.reg r j
    have zero : regs 0 = b.reg := by
      dsimp [regs]
      rw [← clear r (Or.inl rfl), Function.update_eq_self]
    have go (remaining : ℕ) : ∀ j, j+remaining = n → ∀ o,
        Path (code (.loop r body)) n (some none) ⟨o,regs j⟩ (remaining*(k+1)+1)
          none ⟨o+remaining*v, b.reg⟩ := by
      induction remaining with
      | zero =>
        intro j hj o
        have stop : regs j r = n := by simpa [regs] using hj
        simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        apply Path.step
        have reset : Function.update (regs j) r 0 = b.reg := by
          change Function.update (Function.update b.reg r j) r 0 = b.reg
          rw [Function.update_idem]
          exact zero
        simpa only [code, Op.exec, if_pos stop, reset] using
          (Path.nil (code := code (.loop r body)) (n := n) none (⟨o,b.reg⟩ : Bank R))
      | succ t ht =>
        intro j hj o
        have cont : j ≠ n := by omega
        have clean i (h : body.Uses i) : regs (j+1) i = 0 := by
          have ne : i ≠ r := fun eq => safe.2 (eq ▸ h)
          simpa [regs, Function.update_of_ne ne] using clear i (Or.inr h)
        have nested := ih safe.1 (⟨o,regs (j+1)⟩ : Bank R) clean
        have inside := nested.rename (code' := code (.loop r body)) some some (fun _ => rfl) (fun _ => rfl)
        have tail := ht (j+1) (by omega) (o+v)
        have run := inside.append tail
        rw [show (t+1)*(k+1)+1 = (k+(t*(k+1)+1))+1 by ring]
        apply Path.step
        have e : o+v+t*v = o+(t+1)*v := by ring
        rw [← e]
        simpa only [code, Op.exec, regs, Function.update_self, if_neg cont, Function.update_idem] using run
    simpa [start, ticks, output, zero, k, v] using go n 0 (by simp) b.out

def map {S : Type} (f : R → S) : Script R → Script S
  | .skip => .skip
  | .emit => .emit
  | .seq a b => .seq (map f a) (map f b)
  | .loop r b => .loop (f r) (map f b)

theorem uses_map {S : Type} (f : R → S) (s : Script R) (i : S) :
    (s.map f).Uses i ↔ ∃ j, s.Uses j ∧ f j = i := by
  induction s with
  | skip | emit => simp [map, Uses]
  | seq a b ia ib => simp only [map, Uses, ia, ib]; aesop
  | loop r b ih => simp only [map, Uses, ih]; aesop

theorem safe_map {S : Type} {f : R → S} (inj : Function.Injective f) (s : Script R) (h : s.Safe) :
    (s.map f).Safe := by
  induction s with
  | skip | emit => trivial
  | seq a b ia ib => exact ⟨ia h.1, ib h.2⟩
  | loop r b ih =>
    refine ⟨ih h.1, fun hr => ?_⟩
    obtain ⟨j, use, eq⟩ := (uses_map ..).mp hr
    exact h.2 (inj eq ▸ use)

@[simp] theorem output_map {S : Type} (f : R → S) (s : Script R) :
    (s.map f).output = s.output := by induction s <;> simp [map, output, *]

end Script

private def Available (p : Polynomial ℕ) : Prop :=
  ∃ (d : ℕ) (s : Script (Fin d)), s.Safe ∧ s.output = p

private theorem available_add {p q : Polynomial ℕ} (a : Available p) (b : Available q) :
    Available (p+q) := by
  obtain ⟨m,s,hs,ep⟩ := a
  obtain ⟨n,t,ht,eq⟩ := b
  let l (i : Fin m) : Fin (m+n) := ⟨i.val, by omega⟩
  let r (i : Fin n) : Fin (m+n) := ⟨i.val, by omega⟩
  refine ⟨_, .seq (s.map l) (t.map r), ⟨s.safe_map (f := l) (fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin (m+n) => i.val) h)) hs,
    t.safe_map (f := r) (fun _ _ h => Fin.ext (congrArg (fun i : Fin (m+n) => i.val) h)) ht⟩, ?_⟩
  simp [Script.output, ep, eq]

theorem polynomial_script (p : Polynomial ℕ) : ∃ (d : ℕ) (s : Script (Fin d)), s.Safe ∧ s.output = p := by
  change Available p
  induction p using Polynomial.induction_on with
  | C a =>
    induction a with
    | zero => exact ⟨0,.skip,trivial,by simp [Script.output]⟩
    | succ k ih =>
      rw [map_add, map_one]
      exact available_add ih ⟨0,.emit,trivial,rfl⟩
  | add _ _ hp hq => exact available_add hp hq
  | monomial n a ih =>
    obtain ⟨d,s,hs,ep⟩ := ih
    refine ⟨d+1, .loop 0 (s.map Fin.succ), ⟨s.safe_map (Fin.succ_injective d) hs, ?_⟩, ?_⟩
    · intro h
      obtain ⟨i,_,e⟩ := (Script.uses_map ..).mp h
      exact Fin.succ_ne_zero i e
    · rw [Script.output, Script.output_map, ep, pow_succ]
      ring

end PhysicalPnp.ClockProgram
