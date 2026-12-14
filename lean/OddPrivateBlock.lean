import Std

/- Multilinear degree over F₂. Private coordinates are numbered 0 to k-1.
   Lists may repeat variables, charging their full formal degree. -/
namespace OddPrivateBlock

abbrev Point := Nat → Bool
abbrev P := Point → Bool

inductive Degree (d : Nat) : P → Prop
  | zero : Degree d (fun _ => false)
  | term (w : List Nat) : w.length ≤ d → Degree d (fun x => w.all x)
  | add {f g : P} : Degree d f → Degree d g → Degree d (fun x => xor (f x) (g x))

theorem mul {d e : Nat} {f g : P} (hf : Degree d f) (hg : Degree e g) :
    Degree (d+e) (fun x => f x && g x) := by
  induction hf with
  | zero => simp; exact .zero
  | term a ha =>
    induction hg with
    | zero => simp; exact .zero
    | term b hb =>
      simpa only [List.all_append] using
        Degree.term (d:=d+e) (a++b) (by rw [List.length_append]; omega)
    | add _ _ ia ib =>
      simp only [Bool.and_xor_distrib_left]
      exact .add ia ib
  | add _ _ ia ib =>
    simp only [Bool.and_xor_distrib_right]
    exact .add ia ib

def pin (i : Nat) (b : Bool) (x : Point) : Point :=
  fun j => if j=i then b else x j

def dropBit (i : Nat) (f : P) : P :=
  fun x => xor (f (pin i false x)) (f (pin i true x))

private theorem shorter (w : List Nat) (i : Nat) (h : i ∈ w) :
    (w.filter (· != i)).length < w.length := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    by_cases eq : a=i
    · subst a
      simpa using Nat.lt_succ_of_le (List.length_filter_le (· != i) t)
    · have mem : i ∈ t := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      have test : (a != i) = true := by simp [eq]
      rw [List.filter_cons_of_pos (p := (· != i)) test,List.length_cons,List.length_cons]
      exact Nat.succ_lt_succ (ih mem)

private theorem evaluate (w : List Nat) (i : Nat) (b : Bool) (x : Point) :
    w.all (pin i b x) = ((if i ∈ w then b else true) && (w.filter (· != i)).all x) := by
  induction w with
  | nil => simp
  | cons a t ih =>
    by_cases eq : a=i
    · subst a
      by_cases mem : i ∈ t <;> cases b <;> simp [ih,pin,mem]
    · simp only [List.all_cons, ih]
      by_cases mem : i ∈ t <;> cases b <;> simp [pin,eq,Ne.symm eq,mem]

private theorem four : ∀ a b c d : Bool,
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide

theorem drops_one {d : Nat} {f : P} (hf : Degree (d+1) f) (i : Nat) :
    Degree d (dropBit i f) := by
  induction hf with
  | zero => exact .zero
  | term w hw =>
    by_cases h : i ∈ w
    · have len := shorter w i h
      have eq : dropBit i (fun x => w.all x) =
          (fun x => (w.filter (· != i)).all x) := by
        funext x
        simp [dropBit,evaluate,h]
      rw [eq]
      exact .term _ (by omega)
    · have eq : dropBit i (fun x => w.all x) = (fun _ => false) := by
        funext x
        simp [dropBit,evaluate,h]
      rw [eq]
      exact .zero
  | @add a b _ _ ia ib =>
    have eq : dropBit i (fun x => xor (a x) (b x)) =
        (fun x => xor (dropBit i a x) (dropBit i b x)) := by
      funext x
      exact four _ _ _ _
    rw [eq]
    exact .add ia ib

def total : Nat → P → P
  | 0,f => f
  | k+1,f => total k (dropBit k f)

theorem sum_degree {k d : Nat} {f : P} (hf : Degree (d+k) f) :
    Degree d (total k f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (drops_one hf k)

theorem trace_degree {k d : Nat} {p h : P} (hp : Degree k p) (hh : Degree d h) :
    Degree d (total k (fun x => h x && p x)) :=
  sum_degree (mul hh hp)

def old (k : Nat) (f : P) : Prop :=
  ∀ i, i < k → ∀ b x, f (pin i b x) = f x

theorem factors {k : Nat} {f : P} (hf : old k f) (p : P) :
    total k (fun x => f x && p x) = (fun x => f x && total k p x) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have eq : dropBit k (fun x => f x && p x) = (fun x => f x && dropBit k p x) := by
      funext x
      simp [dropBit,hf k (Nat.lt_succ_self k),Bool.and_xor_distrib_left]
    rw [total,eq]
    exact ih (fun i hi => hf i (by omega)) _

theorem fixed {k : Nat} {f p : P} (hf : old k f) (odd : ∀ x, total k p x = true) :
    total k (fun x => f x && p x) = f := by
  rw [factors hf]
  simp [odd]

#print axioms trace_degree
#print axioms factors
#print axioms fixed
end OddPrivateBlock
