import ExtractWork

/-! A compositional compiler certificate. For an arbitrary family of
environments, one fixed finite term must work for the entire family. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


def Has (r : X → Env) (f : X → ℕ) : Prop := ∃ a : Expr, ∀ x, a.eval (r x) = f x
def Knows (r : X → Env) (P : X → Prop) : Prop := Has r (fun x => flag (P x))
def Reads (r : X → Env) (b : X → Bit) : Prop := Has r (fun x => (b x).val)

def bind (r : X → Env) (m : X → ℕ) (v : Σ x, Fin (m x)) :=
  (r v.1).push v.2.val

def part (r : X → Env) (P : X → Prop) (v : {x // P x}) := r v.1

variable {a b c m : X → ℕ} {P Q : X → Prop} {u v : X → Bit}

theorem Has.congr (h : Has r a) (e : ∀ x, a x = b x) : Has r b := (funext e : a=b) ▸ h
theorem Knows.congr (h : Knows r P) (e : ∀ x, P x ↔ Q x) : Knows r Q := by
  have : P = Q := funext fun x => propext (e x)
  exact this ▸ h
theorem Reads.congr (h : Reads r u) (e : ∀ x, u x = v x) : Reads r v := (funext e : u=v) ▸ h

theorem Has.const (k : ℕ) : Has r fun _ => k := ⟨.const k,fun _ => rfl⟩
theorem Has.size (r : X → Env) : Has r fun x => (r x).n := ⟨.size,fun _ => rfl⟩
theorem Has.top (r : X → Env) : Has r fun x => (r x).index 0 := ⟨.top,fun _ => rfl⟩
theorem Has.arg (r : X → Env) (m : X → ℕ) : Has (bind r m) fun y => y.2.val :=
  ⟨.top,fun _ => rfl⟩

theorem Has.prev (h : Has r a) {p : Y → X} {i : Y → ℕ} :
    Has (fun y => (r (p y)).push (i y)) (fun y => a (p y)) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨.old t,fun y => ht (p y)⟩

theorem Has.up (h : Has r a) : Has (bind r m) (fun y => a y.1) :=
  h.prev (p := Sigma.fst) (i := fun y : Σ x, Fin (m x) => y.2.val)

theorem Has.subset (h : Has r a) {p : Y → X} :
    Has (fun y => r (p y)) (fun y => a (p y)) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun y => ht (p y)⟩

theorem Has.sub (h : Has r a) : Has (part r P) fun y => a y.1 := h.subset (p := Subtype.val)

theorem Knows.up (h : Knows r P) : Knows (bind r m) (fun y => P y.1) := Has.up h
theorem Knows.sub (h : Knows r P) : Knows (part r Q) fun y => P y.1 := Has.sub h
theorem Reads.up (h : Reads r u) : Reads (bind r m) (fun y => u y.1) := Has.up h
theorem Reads.sub (h : Reads r u) : Reads (part r P) fun y => u y.1 := Has.sub h

theorem Has.op (o : Op) (ha : Has r a) (hb : Has r b) :
    Has r fun x => o.doOp (a x) (b x) := by
  obtain ⟨t,ht⟩ := ha
  obtain ⟨s,hs⟩ := hb
  exact ⟨.op o t s,fun x => by rw [Expr.eval,ht,hs]⟩

theorem Has.add (ha : Has r a) (hb : Has r b) : Has r fun x => a x + b x := Has.op .plus ha hb
theorem Has.mul (ha : Has r a) (hb : Has r b) : Has r fun x => a x * b x := Has.op .times ha hb
theorem Has.minus (ha : Has r a) (hb : Has r b) : Has r fun x => a x - b x := Has.op .cut ha hb
theorem Has.div (ha : Has r a) (hb : Has r b) : Has r fun x => a x / b x := Has.op .quot ha hb
theorem Has.mod (ha : Has r a) (hb : Has r b) : Has r fun x => a x % b x := Has.op .rem ha hb
theorem Has.max (ha : Has r a) (hb : Has r b) : Has r fun x => max (a x) (b x) :=
  Has.op .larger ha hb
theorem Has.clog (ha : Has r a) : Has r fun x => Nat.clog 2 (a x) := Has.op .width ha (Has.const 0)
theorem Has.round (ha : Has r a) : Has r fun x => nextPower (a x) :=
  Has.op .rounded ha (Has.const 0)
theorem Has.pow (ha : Has r a) (i : ℕ) : Has r fun x => (a x)^i := by
  induction i with
  | zero => simp only [pow_zero]; exact Has.const _
  | succ i ih => simp only [pow_succ]; exact ih.mul ha

theorem Has.eq (ha : Has r a) (hb : Has r b) : Knows r fun x => a x = b x := Has.op .eq ha hb
theorem Has.lt (ha : Has r a) (hb : Has r b) : Knows r fun x => a x < b x :=
  Has.op .smaller ha hb

theorem flag_eq (P : Prop) : flag P = 1 ↔ P := by by_cases h : P <;> simp [flag,h]

theorem Knows.choose [∀ x, Decidable (P x)] (h : Knows r P) (ha : Has r a) (hb : Has r b) :
    Has r (fun x => if _ : P x then a x else b x) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨t,ht⟩ := ha
  obtain ⟨s,hs⟩ := hb
  exact ⟨.cond q t s,fun x => by simp [Expr.eval,hq,ht,hs,flag_eq]⟩

theorem Knows.split (h : Knows r P) (yes : Has (part r P) fun y => a y.1)
    (no : Has (part r (fun x => ¬P x)) fun y => a y.1) : Has r a := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨t,ht⟩ := yes
  obtain ⟨s,hs⟩ := no
  refine ⟨.cond q t s,?_⟩
  intro x
  rw [Expr.eval,hq]
  by_cases hx : P x
  · rw [if_pos ((flag_eq _).mpr hx)]
    exact ht ⟨x,hx⟩
  · rw [if_neg (mt (flag_eq _).mp hx)]
    exact hs ⟨x,hx⟩

theorem Knows.splitBit (h : Knows r P) (yes : Reads (part r P) fun y => u y.1)
    (no : Reads (part r (fun x => ¬P x)) fun y => u y.1) : Reads r u := h.split yes no

theorem Knows.and (hp : Knows r P) (hq : Knows r Q) :
    Knows r (fun x => P x ∧ Q x) := by
  apply (Has.mul hp hq).congr
  intro x; by_cases h : P x <;> by_cases k : Q x <;> simp [flag,h,k]

theorem Knows.not (hp : Knows r P) : Knows r fun x => ¬P x := by
  apply (Has.eq hp (Has.const 0)).congr
  intro x; by_cases h : P x <;> simp [flag,h]

theorem Knows.or (hp : Knows r P) (hq : Knows r Q) :
    Knows r (fun x => P x ∨ Q x) := by
  exact (hp.not.and hq.not).not.congr fun _ => by tauto

theorem Knows.imp (hp : Knows r P) (hq : Knows r Q) :
    Knows r (fun x => P x → Q x) := (hp.not.or hq).congr fun _ => by tauto

theorem Has.sum (hm : Has r m) {f : ∀ x, Fin (m x) → ℕ}
    (h : Has (bind r m) (fun y => f y.1 y.2)) :
    Has r fun x => ∑ i, f x i := by
  obtain ⟨t,ht⟩ := hm
  obtain ⟨b,hb⟩ := h
  refine ⟨.total t b,?_⟩
  intro x
  rw [Expr.eval,ht]
  exact sum_congr rfl (fun i _ => hb ⟨x,i⟩)

theorem Has.ex (hm : Has r m) {f : ∀ x, Fin (m x) → Prop}
    (h : Knows (bind r m) (fun y => f y.1 y.2)) :
    Knows r fun x => ∃ i, f x i := by
  have hc := hm.sum (f := fun x i => flag (f x i)) h
  apply ((Has.const 0).lt hc).congr
  intro x
  constructor
  · intro hh
    by_contra! hn
    simp [flag,hn] at hh
  · rintro ⟨i,hi⟩
    exact lt_of_lt_of_le (show 0 < flag (f x i) by simp [flag,hi])
      (single_le_sum (f := fun i => flag (f x i)) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem Has.all (hm : Has r m) {f : ∀ x, Fin (m x) → Prop}
    (h : Knows (bind r m) (fun y => f y.1 y.2)) :
    Knows r fun x => ∀ i, f x i :=
  (hm.ex (f := fun x i => ¬f x i) h.not).not.congr (fun x => by simp)

theorem Knows.bit (hp : Knows r P) : Reads r (fun x => mark (P x)) := by
  apply Has.congr hp
  intro x; by_cases h : P x <;> simp [flag,mark,h]
  rfl

theorem Reads.val (h : Reads r u) : Has r (fun x => (u x).val) := h

theorem Reads.const (b : Bit) : Reads r (fun _ => b) := Has.const b.val

theorem Has.bit (ha : Has r a) : Reads r (fun x => (a x : Bit)) :=
  (ha.mod (Has.const 2)).congr fun _ => (ZMod.val_natCast _ _).symm

theorem Reads.add (hu : Reads r u) (hv : Reads r v) : Reads r (fun x => u x + v x) :=
  (hu.val.add hv.val).bit.congr fun _ => by simp

theorem Reads.mul (hu : Reads r u) (hv : Reads r v) : Reads r (fun x => u x * v x) :=
  (hu.val.mul hv.val).bit.congr fun _ => by simp

theorem Reads.eq (hu : Reads r u) (hv : Reads r v) : Knows r (fun x => u x = v x) :=
  (hu.val.eq hv.val).congr fun _ => (ZMod.val_injective 2).eq_iff

theorem Reads.stream (ha : Has r a) : Reads r (fun x => (r x).stream (a x)) := by
  obtain ⟨t,ht⟩ := ha
  exact ⟨.coin t,fun x => by rw [Expr.eval,ht]⟩

theorem bool_flag (b : Bool) : b.toNat = flag (b = true) := by cases b <;> simp [flag]

theorem Has.testBit (ha : Has r a) (hb : Has r b) :
    Knows r (fun x => (a x).testBit (b x) = true) := by
  apply (Has.op .test ha hb).congr
  intro x; exact bool_flag _

theorem Has.unpack (ha : Has r a) {i : ∀ x, Fin (m x)} (hi : Has r fun x => (i x).val) :
    Reads r (fun x => unpack _ (a x) (i x)) :=
  (ha.testBit hi).bit.congr (fun _ => by simp [mark,PublicExtraction.unpack])

theorem Has.sumBit (hm : Has r m) {f : ∀ x, Fin (m x) → Bit}
    (h : Reads (bind r m) (fun y => f y.1 y.2)) : Reads r fun x => ∑ i, f x i :=
  (hm.sum (f := fun x i => (f x i).val) h).bit.congr (fun _ => by simp)

theorem Has.input (i j : ∀ x, Fin (r x).n) (hi : Has r fun x => (i x).val)
    (hj : Has r fun x => (j x).val) (hu : Reads r u) :
    Knows r (fun x => (r x).matrix (i x) (j x) (u x) = true) := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  obtain ⟨c,hc⟩ := hu
  refine ⟨.input a b c,?_⟩
  intro x
  rw [Expr.eval,ha,hb,hc]
  simp [Env.query]
  exact bool_flag _

theorem Has.bitCount (hm : Has r m) {p : ∀ x, Fin (m x) → Prop}
    [∀ x, DecidablePred (p x)] (h : Knows (bind r m) (fun y => p y.1 y.2)) :
    Has r (fun x => (univ.filter (p x)).card) := by
  apply (hm.sum (f := fun x i => flag (p x i)) h).congr
  intro x
  rw [card_filter]
  exact sum_congr rfl fun i _ => by by_cases h : p x i <;> simp [flag,h]

#print axioms Has.ex
#print axioms Has.input

end Loop
end
end PublicExtraction
