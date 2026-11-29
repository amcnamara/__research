import Std.Tactic

/-! Binary inversion of the actual seven-allowed-corner product masks. -/
namespace SevenCorner

abbrev Corner := Fin 8
abbrev BlockWord := List Corner

def parity (f : α → Bool) : List α → Bool
  | [] => false
  | a :: rest => f a ^^ parity f rest

private theorem rebracket (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem parity_xor (f g : α → Bool) (xs : List α) :
    parity (fun x => f x ^^ g x) xs = (parity f xs ^^ parity g xs) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simpa only [parity, ih] using rebracket (f a) (g a) (parity f as) (parity g as)

def total (f : Corner → Bool) := parity f (List.finRange 8)
def axis (f : Corner → Bool) (i : Corner) : Bool := f i ^^ total f

private theorem even_constant (b : Bool) : total (fun _ => b) = false := by
  cases b <;> decide

theorem axis_involutive (f : Corner → Bool) (i : Corner) : axis (axis f) i = f i := by
  have same : total (axis f) = total f := by
    change parity (fun j => f j ^^ total f) _ = total f
    rw [parity_xor]
    change (total f ^^ total (fun _ => total f)) = total f
    simp [even_constant]
  simp only [axis, same, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem axis_xor (f g : Corner → Bool) (i : Corner) :
    axis (fun j => f j ^^ g j) i = (axis f i ^^ axis g i) := by
  simp only [axis, total, parity_xor]
  exact rebracket _ _ _ _

private theorem axis_false (i : Corner) : axis (fun _ => false) i = false := by
  simp [axis, even_constant]

/-- The complete eight by eight transform. A seven-corner row maps to its missing corner. -/
theorem one_block : ∀ s a : Corner, axis (fun z => decide (z ≠ s)) a = decide (s = a) := by
  decide

def allowed : BlockWord → BlockWord → Bool
  | [], [] => true
  | s :: ss, z :: zs => decide (z ≠ s) && allowed ss zs
  | _, _ => false

/-- Apply one binary eight-point transform in each of n positions. -/
def transform : Nat → (BlockWord → Bool) → BlockWord → Bool
  | 0, f, _ => f []
  | _ + 1, _, [] => false
  | n + 1, f, s :: ss => axis (fun z => transform n (fun zs => f (z::zs)) ss) s

theorem transform_xor (n : Nat) (f g : BlockWord → Bool) (a : BlockWord) :
    transform n (fun z => f z ^^ g z) a = (transform n f a ^^ transform n g a) := by
  induction n generalizing f g a with
  | zero => rfl
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons s ss =>
      simp only [transform]
      have inner (z : Corner) := ih (fun zs => f (z::zs)) (fun zs => g (z::zs)) ss
      simp only [inner, axis_xor]

private theorem transform_false (n : Nat) (a : BlockWord) : transform n (fun _ => false) a = false := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons s ss => simp only [transform, ih, axis_false]

private theorem transform_gate (b : Bool) (n : Nat) (f : BlockWord → Bool) (a : BlockWord) :
    transform n (fun z => b && f z) a = (b && transform n f a) := by
  cases b <;> simp [transform_false]

/-- Distinct missing-corner tuples give orthogonal binary domain indicators at every width. -/
theorem product_domain (s a : BlockWord) (dims : s.length = a.length) :
    transform s.length (allowed s) a = decide (s = a) := by
  induction s generalizing a with
  | nil =>
    cases a with
    | nil => rfl
    | cons _ _ => simp at dims
  | cons t ts ih =>
    cases a with
    | nil => simp at dims
    | cons v vs =>
      have len : ts.length = vs.length := by simpa using dims
      simp only [List.length_cons, transform, allowed, transform_gate, ih vs len]
      by_cases h : ts = vs
      · subst vs
        simpa using one_block t v
      · simp [h, axis_false]

def domainSum : List BlockWord → BlockWord → Bool
  | [], _ => false
  | s :: rest, z => allowed s z ^^ domainSum rest z

/-- The transform returns exactly the set of domains in a binary sum. -/
theorem recover_domains (n : Nat) (ds : List BlockWord) (simple : ds.Nodup)
    (lengths : ∀ d ∈ ds, d.length = n) (a : BlockWord) (ha : a.length = n) :
    transform n (domainSum ds) a = decide (a ∈ ds) := by
  induction ds with
  | nil => simp [domainSum, transform_false]
  | cons s ds ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp simple
    have hlen := lengths s (by simp)
    have first : transform n (allowed s) a = decide (s = a) := by
      rw [← hlen]
      exact product_domain s a (hlen.trans ha.symm)
    have rest := ih tail (fun d hd => lengths d (by simp [hd]))
    change transform n (fun z => allowed s z ^^ domainSum ds z) a = _
    rw [transform_xor, first, rest]
    by_cases h : s = a
    · subst a
      simp [fresh]
    · simp [h, Ne.symm h]

#print axioms axis_involutive
#print axioms product_domain
#print axioms recover_domains

end SevenCorner
