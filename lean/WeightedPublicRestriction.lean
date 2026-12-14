import Std

/- Weighted translations over the binary field. The identity branch is itself
   an entry with zero shift. Each shift moment includes the branch weights. -/
namespace WeightedPublicRestriction

abbrev Point (ι : Type) := ι → Bool
abbrev Form (ι : Type) := Point ι → Bool
variable {ι : Type}

inductive Degree : Nat → Form ι → Prop
  | const (b : Bool) : Degree 0 (fun _ => b)
  | raise {d : Nat} {f : Form ι} : Degree d f → Degree (d+1) f
  | add {d : Nat} {f g : Form ι} :
      Degree d f → Degree d g → Degree d (fun x => xor (f x) (g x))
  | mul {d : Nat} {f : Form ι} (i : ι) :
      Degree d f → Degree (d+1) (fun x => x i && f x)

def mono : List ι → Point ι → Bool
  | [], _ => true
  | i::s, x => x i && mono s x

abbrev Kernel (ι : Type) := List (Point ι × Form ι)

def push (s : List ι) (f : Form ι) (x : Point ι) : Kernel ι → Bool
  | [] => false
  | (v,c)::t =>
    xor (c x && mono s v && f (fun i => xor (x i) (v i))) (push s f x t)

private theorem split_bool : ∀ a b d u w h k : Bool,
    xor (a && b && (xor h k && d)) (xor (h && u) w) =
    xor (h && xor (a && b && d) u) (xor (a && (k && b) && d) w) := by decide

private theorem sum_bool : ∀ a b d e u w : Bool,
    xor (a && b && xor d e) (xor u w) =
    xor (xor (a && b && d) u) (xor (a && b && e) w) := by decide

private theorem split (s : List ι) (f : Form ι) (x : Point ι) (K : Kernel ι) (i : ι) :
    push s (fun z => z i && f z) x K =
    xor (x i && push s f x K) (push (i::s) f x K) := by
  induction K with
  | nil => simp [push]
  | cons e t ih =>
    obtain ⟨v,c⟩ := e
    simp only [push, mono, ih]
    exact split_bool _ _ _ _ _ _ _

private theorem linear (s : List ι) (f g : Form ι) (x : Point ι) (K : Kernel ι) :
    push s (fun z => xor (f z) (g z)) x K = xor (push s f x K) (push s g x K) := by
  induction K with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨v,c⟩ := e
    simp only [push, ih]
    exact sum_bool _ _ _ _ _ _

theorem degree_moments (K : Kernel ι)
    (mom : ∀ s : List ι, ∀ b : Bool, Degree s.length (fun x => push s (fun _ => b) x K))
    {d : Nat} {f : Form ι} (hf : Degree d f) (s : List ι) :
    Degree (d + s.length) (fun x => push s f x K) := by
  induction hf generalizing s with
  | const b => simpa only [Nat.zero_add] using mom s b
  | raise _ ih => rw [Nat.succ_add]; exact .raise (ih s)
  | @add d f g _ _ a b =>
    simp only [linear]
    exact .add (a s) (b s)
  | @mul d f i _ ih =>
    simp only [split]
    rw [Nat.succ_add]
    exact .add (.mul i (ih s)) (ih (i::s))

theorem degree_preserved (K : Kernel ι)
    (mom : ∀ s : List ι, ∀ b : Bool, Degree s.length (fun x => push s (fun _ => b) x K))
    {d : Nat} {f : Form ι} (hf : Degree d f) :
    Degree d (fun x => push [] f x K) :=
  degree_moments K mom hf []

theorem push_vanishes (K : Kernel ι) (x : Point ι) (Y : Point ι → Prop)
    (hit : ∀ p ∈ K, p.2 x = true → Y (fun i => xor (x i) (p.1 i)))
    {f : Form ι} (vanish : ∀ y, Y y → f y = false) : push [] f x K = false := by
  induction K with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨v,c⟩ := p
    rw [push, ih (fun q h => hit q (List.mem_cons_of_mem _ h))]
    cases h : c x with
    | false => rfl
    | true =>
      have z : f (fun i => xor (x i) (v i)) = false :=
        vanish _ (hit (v,c) (List.mem_cons_self) h)
      rw [z]
      rfl

#print axioms push_vanishes
#print axioms degree_moments
#print axioms degree_preserved
end WeightedPublicRestriction
