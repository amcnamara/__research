/-!
A certificate checked by unit propagation must work on each stable partial
assignment agreeing with the forbidden pair. On parity rows this forces
membership in the written set to propagate. Only this local necessity
and its use on a connected family of views are formalized here.
-/
namespace PropagationOverwrite
variable {V : Type}

abbrev Lit (V : Type) := V × Bool
abbrev Clause (V : Type) := List (Lit V)
abbrev Rows (V : Type) := Clause V → Prop
abbrev View (V : Type) := Lit V → Prop

/-- A unit proof on the original clauses with some literals fixed.
It can end with an empty residual clause or extend by a unit. -/
inductive Refutes (F : Rows V) : View V → Prop
  | clash {v i b} : v (i,b) → v (i,!b) → Refutes F v
  | empty {v C} : F C → (∀ l ∈ C, v (l.1,!l.2)) → Refutes F v
  | unit {v C} (l : Lit V) : F C → l ∈ C →
      (∀ r ∈ C, r ≠ l → v (r.1,!r.2)) →
      Refutes F (fun a => v a ∨ a = l) → Refutes F v

def subset (u v : View V) : Prop := ∀ l, u l → v l

def readAt (D : V → Prop) (x : V → Bool) : View V :=
  fun l => D l.1 ∧ x l.1 = l.2

structure Stable (F : Rows V) (v : View V) : Prop where
  consistent : ∀ i b, v (i,b) → ¬v (i,!b)
  sat : ∀ C, F C → (∀ l ∈ C, v (l.1,!l.2)) → False
  closed : ∀ C, F C → ∀ l ∈ C, (∀ r ∈ C, r ≠ l → v (r.1,!r.2)) → v l

theorem Stable.noProof {F : Rows V} {v u : View V} (s : Stable F v)
    (p : Refutes F u) (inc : subset u v) : False := by
  induction p with
  | clash h k => exact s.consistent _ _ (inc _ h) (inc _ k)
  | empty f h => exact s.sat _ f (fun l hl => inc _ (h l hl))
  | unit l f h k _ ih =>
    apply ih
    intro a ha
    rcases ha with ha | rfl
    · exact inc a ha
    · exact s.closed _ f a h (fun r hr ne => inc _ (k r hr ne))

def write (w t x : Bool) : Bool := if w then t else x

def put (w t x : V → Bool) : V → Bool := fun i => write (w i) (t i) (x i)

/-- A residual clause not satisfied by the overwrite must be RUP from F
with the proposed bad pair pinned. Testing with assumptions permits those
pins even when the residual mentions them. -/
def Certificate (F : Rows V) (pins : View V) (w t : V → Bool) : Prop :=
  ∀ C, F C → (∀ l ∈ C, w l.1 = true → t l.1 ≠ l.2) →
    Refutes F (fun a => pins a ∨ ∃ l ∈ C, w l.1 = false ∧ a = (l.1,!l.2))

theorem Certificate.transfer {F : Rows V} {pins : View V} {w t : V → Bool}
    (cert : Certificate F pins w t) {D : V → Prop} {x : V → Bool}
    (s : Stable F (readAt D x)) (p : subset pins (readAt D x))
    {C : Clause V} (f : F C) (known : ∀ l ∈ C, w l.1 = false → D l.1) :
    ∃ l ∈ C, put w t x l.1 = l.2 := by
  apply Classical.byContradiction
  intro fail
  have h (l : Lit V) (hl : l ∈ C) : put w t x l.1 ≠ l.2 :=
    fun e => fail ⟨l,hl,e⟩
  have q := cert C f (fun l hl e => by simpa [put,write,e] using h l hl)
  apply s.noProof q
  intro a ha
  rcases ha with ha | ⟨l,hl,hw,rfl⟩
  · exact p a ha
  have ne : x l.1 ≠ l.2 := by simpa [put,write,hw] using h l hl
  exact ⟨known l hl hw, by
    change x l.1 = !l.2
    cases e : l.2 <;> cases r : x l.1 <;> simp_all only [Bool.not_true, Bool.not_false,ne_eq,not_true_eq_false]⟩

/-- All four forbidden rows of a parity check are actual clauses. -/
def Check (F : Rows V) (i j k : V) (b : Bool) : Prop :=
  ∀ a c d : Bool, ((a ^^ c) ^^ d) ≠ b → F [(i,!a),(j,!c),(k,!d)]

def localView (F : Rows V) (pins : View V) (i j k : V) (x : V → Bool) : Prop :=
  ∃ D, Stable F (readAt D x) ∧ subset pins (readAt D x) ∧ D i ∧ D j ∧ D k

theorem onCheck {F : Rows V} {pins : View V} {w t : V → Bool}
    (cert : Certificate F pins w t) {i j k : V} {b : Bool} {x : V → Bool}
    (h : Check F i j k b) (v : localView F pins i j k x) :
    (put w t x i ^^ put w t x j ^^ put w t x k) = b := by
  obtain ⟨D,s,p,a,c,d⟩ := v
  apply Classical.byContradiction
  intro bad
  obtain ⟨l,hl,e⟩ := cert.transfer s p (h _ _ _ bad) (by
    intro l hl _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp at e

private theorem sameStatus : ∀ i j a c x y z b : Bool,
    (write i a x ^^ write j c y ^^ z) = b →
    (write i a (!x) ^^ write j c (!y) ^^ z) = b → i = j := by decide

private theorem mustWrite : ∀ i j a c t x y z b : Bool,
    t ≠ x → (x ^^ y ^^ z) = b →
    (t ^^ write i a y ^^ write j c z) = b → i = true ∨ j = true := by decide

def Edge (F : Rows V) (pins : View V) (i j : V) : Prop :=
  ∃ k b x y, Check F i j k b ∧ localView F pins i j k x ∧ localView F pins i j k y ∧
    y i = !(x i) ∧ y j = !(x j) ∧ y k = x k

theorem Edge.sync {F : Rows V} {pins : View V} {w t : V → Bool}
    (cert : Certificate F pins w t) {i j : V} (e : Edge F pins i j) : w i = w j := by
  obtain ⟨k,b,x,y,c,v,u,hi,hj,hk⟩ := e
  have r := onCheck cert c u
  unfold put at r
  rw [hi,hj,hk] at r
  exact sameStatus _ _ _ _ _ _ _ _ (onCheck cert c v) r

def Reach (F : Rows V) (pins : View V) (i j : V) : Prop :=
  ∀ P : V → Prop, P i → (∀ a b, Edge F pins a b → P a → P b) → P j

/-- The changed pinned site sees a parity row with two exterior sites.
A path of two-state views from each exterior site suffices for propagation. -/
theorem forceExterior {F : Rows V} {pins : View V} {w t : V → Bool}
    (cert : Certificate F pins w t) {outside : V → Prop}
    (paths : ∀ i j, outside i → outside j → Reach F pins i j)
    {i j k : V} {b : Bool} {x : V → Bool}
    (h : Check F i j k b) (v : localView F pins i j k x)
    (old : (x i ^^ x j ^^ x k) = b)
    (changed : w i = true ∧ t i ≠ x i) (oj : outside j) (ok : outside k) :
    ∀ a, outside a → w a = true := by
  have h' := onCheck cert h v
  unfold put at h'
  rw [changed.1, show write true (t i) (x i) = t i from rfl] at h'
  have start : ∃ a, outside a ∧ w a = true := by
    rcases mustWrite _ _ _ _ _ _ _ _ _ changed.2 old h' with f | f
    · exact ⟨j,oj,f⟩
    · exact ⟨k,ok,f⟩
  obtain ⟨a,oa,wa⟩ := start
  intro u ou
  exact paths a u oa ou (fun z => w z = true) wa
    (fun _ _ e p => (e.sync cert).symm.trans p)

/-- A single stable view suffices for the still-unwritten coordinates. -/
theorem recover {F : Rows V} {pins : View V} {w t : V → Bool}
    (cert : Certificate F pins w t) {D : V → Prop} {x : V → Bool}
    (s : Stable F (readAt D x)) (p : subset pins (readAt D x))
    (covers : ∀ i, w i = false → D i) :
    ∀ C, F C → ∃ l ∈ C, put w t x l.1 = l.2 :=
  fun _ f => cert.transfer s p f (fun l _ => covers l.1)

#print axioms Stable.noProof
#print axioms Certificate.transfer
#print axioms onCheck
#print axioms Edge.sync
#print axioms forceExterior
#print axioms recover
end PropagationOverwrite
