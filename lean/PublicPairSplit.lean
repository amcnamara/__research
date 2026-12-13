import Std.Tactic

/-! A half-chain at every guessed location and no other sites. The first
two lemmas count the per-chain errors and point erasures. The last lemma
extracts one useful scalar slice from a good nonroot field column. -/

namespace PublicPairSplit

abbrev Site := Bool × Bool

def support (w : List Site) := (w.filter Prod.snd).length

def disagreements (w : List Site) := (w.filter (fun p => p.1 ^^ p.2)).length

def first (w : List Site) := (w.filter Prod.fst).length

def second : List Site → Nat
  | [] => 0
  | (g,t) :: xs => (if g then 1 else if t then 2 else 0) + second xs

theorem cover (w : List Site) :
    first w ≤ second w ∧ second w = support w + disagreements w := by
  induction w with
  | nil => simp [first, second, support, disagreements]
  | cons p w ih =>
    obtain ⟨g,t⟩ := p
    cases g <;> cases t <;>
      simp [first, second, support, disagreements] at * <;> omega

/-- Count physical ones on either side, one half-chain at a time.
A true bit toggles both halves, a guessed bit starts the first half at one. -/
def mass (half : Nat) (arm : Bool) : List Site → Nat
  | [] => 0
  | (g,t) :: xs =>
    (if g ^^ (arm && t) then half else 0) +
    (if arm && t then half else 0) + mass half arm xs

theorem both (half : Nat) (w : List Site) :
    mass half false w ≤ mass half true w ∧
    mass half true w = half * (support w + disagreements w) := by
  induction w with
  | nil => simp [mass, support, disagreements]
  | cons p w ih =>
    obtain ⟨g,t⟩ := p
    cases g <;> cases t <;>
      simp [mass, support, disagreements, Nat.mul_add, Nat.mul_succ] at * <;> omega

private theorem allLarge (rows : List Nat) (n : Nat)
    (bad : ∀ e ∈ rows, 45*n < 128*e) :
    45*n*rows.length + rows.length ≤ 128*rows.sum := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    specialize ih fun b hb => bad b (.tail _ hb)
    specialize bad a (.head _)
    rw [List.length_cons, List.sum_cons, Nat.mul_add, Nat.mul_one, Nat.mul_add]
    omega

/-- List the error counts on scalar fibers of the first eighteen active
axes in a nonroot column. The true scalar weight is at least 63n/128.
After division by the number of fibers the 2R19 budget is at most 27n/32. -/
theorem scalarSlice (errors : List Nat) (n trueWeight score : Nat)
    (nonempty : 0 < errors.length)
    (dist : 63*n ≤ 128*trueWeight)
    (pay : trueWeight*errors.length + errors.sum ≤ score)
    (good : 32*score ≤ 27*n*errors.length) :
    ∃ e ∈ errors, 128*e ≤ 45*n := by
  apply Classical.byContradiction
  intro h
  have all := allLarge errors n (fun e he =>
    Nat.lt_of_not_ge (fun he' => h ⟨e, he, he'⟩))
  have hdist := Nat.mul_le_mul_right errors.length dist
  rw [Nat.mul_assoc, Nat.mul_assoc] at hdist
  rw [Nat.mul_assoc] at good
  rw [Nat.mul_assoc] at all
  omega

#print axioms cover
#print axioms both
#print axioms scalarSlice
end PublicPairSplit
