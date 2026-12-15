import Init

namespace IsolatingTheCubicExterior

/- Evaluate proof lines on a nonempty domain W satisfying the retained
   clauses. The omitted clauses are indexed by I. For each i, points i
   is a list of retained assignments on which to sum violations. -/

variable {I W : Type}

def parity {A : Type} (f : A → Bool) : List A → Bool
  | [] => false
  | a :: l => f a ^^ parity f l

theorem distributes {A : Type} (f g : A → Bool) (l : List A) :
    parity (fun x => f x ^^ g x) l = (parity f l ^^ parity g l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [parity, ih, parity, parity]
    cases f x <;> cases g x <;> cases parity f l <;> cases parity g l <;> rfl

theorem zero {A : Type} (l : List A) :
    parity (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [parity, ih]

theorem hit [DecidableEq I] (i : I) (g : I → Bool) (l : List I) (nd : l.Nodup) :
    parity (fun j => decide (j = i) && g j) l = (decide (i ∈ l) && g i) := by
  induction l with
  | nil => simp [parity]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    rw [parity,ih hl]
    by_cases h : x = i
    · subst x
      simp [hx]
    · simp [h,Ne.symm h]

/-- Allow any multiplier once all sums vanish. This contains the image of
    every legal cap-three PC step when the lists are three-coordinate cubes.
    The variable domain is restricted before these rules are applied. -/
inductive Line (points : I → List W) (cl : I → W → Bool) : (W → Bool) → Prop
  | base : Line points cl (fun _ => false)
  | extra (i : I) : Line points cl (cl i)
  | add {f g} : Line points cl f → Line points cl g →
      Line points cl (fun w => f w ^^ g w)
  | mul {f} (g : W → Bool) : Line points cl f →
      (∀ i, parity f (points i) = false) → Line points cl (fun w => f w && g w)

theorem reconstruct [DecidableEq I] (ids : List I) (all : ∀ j, j ∈ ids)
    (nd : ids.Nodup) (points : I → List W) (cl : I → W → Bool)
    (dual : ∀ i j, parity (cl i) (points j) = decide (j = i))
    {f} (pr : Line points cl f) (x : W) :
    f x = parity (fun i => parity f (points i) && cl i x) ids := by
  induction pr generalizing x with
  | base => simp [zero]
  | extra i =>
    simp only [dual]
    rw [hit i (fun j => cl j x) ids nd]
    simp [all i]
  | @add f g _ _ ih ik =>
    have distribute (a b c : Bool) :
        ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
      cases a <;> cases b <;> cases c <;> rfl
    simp only [distributes,distribute]
    rw [← ih x,← ik x]
  | @mul f g _ small ih =>
    have vanish : ∀ w, f w = false := by
      intro w
      simpa [small,zero] using ih w
    simp [vanish,zero]

theorem lowVanishing [DecidableEq I] (ids : List I) (all : ∀ j, j ∈ ids)
    (nd : ids.Nodup) (points : I → List W) (cl : I → W → Bool)
    (dual : ∀ i j, parity (cl i) (points j) = decide (j = i))
    {f} (pr : Line points cl f) (low : ∀ i, parity f (points i) = false)
    (x : W) : f x = false := by
  simpa [low,zero] using reconstruct ids all nd points cl dual pr x

def vertices (q : Bool → Bool → Bool → W) :=
  [q false false false, q false false true, q false true false, q false true true,
   q true false false, q true false true, q true true false, q true true true]

/-- A monomial of degree less than three misses a face direction when
    only three different coordinates vary and the others stay fixed. -/
theorem missed (q : Bool → Bool → Bool → W) (f : W → Bool)
    (h : (∀ i j, f (q false i j) = f (q true i j)) ∨
         (∀ i j, f (q i false j) = f (q i true j)) ∨
         (∀ i j, f (q i j false) = f (q i j true))) :
    parity f (vertices q) = false := by
  rcases h with h|h|h
  · simp only [vertices,parity,h]
    cases f (q true true true) <;> cases f (q true true false) <;>
      cases f (q true false true) <;> cases f (q true false false) <;> rfl
  · simp only [vertices,parity,h]
    cases f (q true true true) <;> cases f (q true true false) <;>
      cases f (q false true true) <;> cases f (q false true false) <;> rfl
  · simp only [vertices,parity,h]
    cases f (q true true true) <;> cases f (q true false true) <;>
      cases f (q false true true) <;> cases f (q false false true) <;> rfl

#print axioms reconstruct
#print axioms lowVanishing
#print axioms missed
end IsolatingTheCubicExterior
