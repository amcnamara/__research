import Mathlib.LinearAlgebra.Span.Basic

/-!
Forward and backward filters on prefix vectors. No basis, field size or
solution oracle is supplied to the selection rule. The hand proof relates
the subspaces from the clause products to the two inclusions below.
-/

namespace Unfinished

noncomputable section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

structure Step (k V : Type) [Field k] [AddCommGroup V] [Module k V] where
  read : Bool → V →ₗ[k] V
  allow : Bool → Submodule k V

abbrev Bits := ℕ → Bool

def run : List (Step k V) → Bits → V →ₗ[k] V
  | [], _ => LinearMap.id
  | s::t, w => (run t (fun i => w (i+1))).comp (s.read (w 0))

def after (A : Set V) (s : Step k V) : Set V :=
  {z | ∃ x ∈ A, ∃ b, s.read b x = z}

def feed (b : Bool) (w : Bits) : Bits := fun i => @Nat.casesOn (fun _ => Bool) i b w

@[simp] theorem go (s : Step k V) (t : List (Step k V)) (b : Bool) (w : Bits) (x : V) :
    run (s::t) (feed b w) x = run t w (s.read b x) := rfl

variable (E : Submodule k V)

def kept : List (Step k V) → Submodule k V
  | [] => E
  | s::_ => s.allow false ⊔ s.allow true

/-- A retained row is a linear combination of actual prefix vectors.
    Its image lies in the next backward space. -/
def Fits : List (Step k V) → Set V → Prop
  | [], _ => True
  | s::t, A => (∀ b, s.allow b ≤ Submodule.span k A ∧
    s.allow b ≤ (kept E t).comap (s.read b)) ∧ Fits t (after A s)

def ConstantOn (t : List (Step k V)) (A : Set V) (f : V →ₗ[k] k) : Prop :=
  ∀ x ∈ A, ∀ w z, f (run t w x) = f (run t z x)

theorem extendLinear {t : List (Step k V)} {A : Set V} {f : V →ₗ[k] k}
    (p : ConstantOn t A f) {x : V} (h : x ∈ Submodule.span k A) (w z : Bits) :
    f (run t w x) = f (run t z x) := by
  have r : Submodule.span k A ≤ LinearMap.ker (f.comp (run t w) - f.comp (run t z)) :=
    Submodule.span_le.mpr (fun y hy => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (p y hy w z)))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (r h))

/-- A linear test which no suffix can affect survives all the splits.
    In particular the proof does not demand that the backward vector
    decompose into genuinely satisfiable words. -/
theorem survives {t : List (Step k V)} {A : Set V} {f : V →ₗ[k] k}
    (fit : Fits E t A) (zero : E ≤ LinearMap.ker f) (p : ConstantOn t A f)
    {x : V} (h : x ∈ kept E t) (w : Bits) : f (run t w x) = 0 := by
  induction t generalizing A x w with
  | nil => exact LinearMap.mem_ker.mp (zero h)
  | cons s t ih =>
    obtain ⟨ok,tail⟩ := fit
    have same : ConstantOn t (after A s) f := by
      rintro _ ⟨y,hy,b,rfl⟩ u v
      exact p y hy (feed b u) (feed b v)
    have branch : ∀ b y, y ∈ s.allow b → f (run (s::t) w y) = 0 := by
      intro b y hy
      rw [extendLinear p ((ok b).1 hy) w (feed b w), go]
      exact ih tail same ((ok b).2 hy) w
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add,map_add,branch false y hy,branch true z hz,add_zero]

def Live (t : List (Step k V)) (x : V) : Prop := ∃ w, run t w x ∈ E

/-- Good branches pass. At each next cut, every bad prefix admits
    a test, uniformly constant in the suffix on all prefixes. -/
def Detected : List (Step k V) → Set V → Prop
  | [], _ => True
  | s::t, A =>
    (∀ x ∈ A, ∀ b, Live E t (s.read b x) → x ∈ s.allow b) ∧
    (∀ y ∈ after A s, ¬Live E t y →
      ∃ f, E ≤ LinearMap.ker f ∧ ConstantOn t (after A s) f ∧ ∃ w, f (run t w y) ≠ 0) ∧
    Detected t (after A s)

theorem exactChild {s : Step k V} {t : List (Step k V)} {A : Set V}
    (fit : Fits E (s::t) A) (det : Detected E (s::t) A)
    {x : V} (h : x ∈ A) (b : Bool) :
    x ∈ s.allow b ↔ Live E t (s.read b x) := by
  obtain ⟨ok,adm⟩ := fit
  obtain ⟨good,sep,_⟩ := det
  refine ⟨fun yes => ?_, good x h b⟩
  by_contra no
  obtain ⟨f,zero,p,w,bad⟩ := sep _ ⟨x,h,b,rfl⟩ no
  exact bad (survives E adm zero p ((ok b).2 yes) w)

def first (s : Step k V) (x : V) : Bool := by
  classical
  exact if x ∈ s.allow false then false else true

def choose : List (Step k V) → V → Bits
  | [], _ => fun _ => false
  | s::t, x => feed (first s x) (choose t (s.read (first s x) x))

/-- The test is needed as an existence statement only. The output
    can use just membership of the current vector in the left filter. -/
theorem selects {t : List (Step k V)} {A : Set V}
    (fit : Fits E t A) (det : Detected E t A) {x : V} (h : x ∈ A) (yes : Live E t x) :
    run t (choose t x) x ∈ E := by
  induction t generalizing A x with
  | nil =>
    obtain ⟨_,hw⟩ := yes
    exact hw
  | cons s t ih =>
    have live : Live E t (s.read (first s x) x) := by
      obtain ⟨w,hw⟩ := yes
      have branch : Live E t (s.read (w 0) x) := ⟨fun i => w (i+1),hw⟩
      unfold first
      split
      · exact (exactChild E fit det h false).mp (by assumption)
      · cases test : w 0 with
        | true => rw [← test]; exact branch
        | false =>
          rw [test] at branch
          exact False.elim (by apply ‹x ∉ s.allow false›; exact (exactChild E fit det h false).mpr branch)
    obtain ⟨_,hfit⟩ := fit
    obtain ⟨_,_,hdet⟩ := det
    rw [choose,go]
    exact ih hfit hdet ⟨x,h,_,rfl⟩ live

end
end Unfinished

#print axioms Unfinished.survives
#print axioms Unfinished.exactChild
#print axioms Unfinished.selects
