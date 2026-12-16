import Mathlib.Data.Finset.Card

/- A block of four forbidden indicator triples. Each colour pair containing
   the reference is {none, some c}, where c is a bit. Other blocks can
   only remove solutions. The two exposure hypotheses are combinatorial
   properties of the selected scopes, independent of the trial word. -/
namespace ParityTrade
open Finset

def forbidden (b x y z : Bool) : Bool := b != (x ^^ y ^^ z)

theorem samePair : ∀ b x y : Bool,
    forbidden b x y true = ! forbidden b x y false ∧
    forbidden b x y true = forbidden (!b) x y false := by decide

abbrev Col := Option Bool

def inside (c : Bool) (x : Col) := x = none ∨ x = some c
def phase (c : Bool) (x y z : Col) :=
  ((x == some c) ^^ (y == some c) ^^ (z == some c))
def fits (b c : Bool) (x y z : Col) :=
  inside c x → inside c y → inside c z → phase c x y z = b

variable {V : Type}
abbrev Rows (V : Type) := V → V → V → Bool → Bool → Prop

def Covers (R : Rows V) (v : V → Col) :=
  ∀ i j k c b, R i j k c b → fits b c (v i) (v j) (v k)

/-- A nonempty choice of different labels outside the designated sites
    exposes either one tail of that colour, or three hits of that colour.
    No exposed row meets a designated site. -/
def Exposes (R : Rows V) (z : V → Col) :=
  ∀ d : V → Col, (∀ i, z i ≠ none → d i = none) →
    (∃ i, d i ≠ none) →
    ∃ i j k c b, R i j k c b ∧ z i = none ∧ z j = none ∧ z k = none ∧
      d i = some c ∧ ((d j = none ∧ d k = none) ∨ (d j = some c ∧ d k = some c))

theorem outside {R : Rows V} {z w : V → Col}
    (good : Exposes R z) (plant : Covers R z) (works : Covers R w) :
    ∀ i, z i = none → w i = none := by
  let d := fun i => if z i = none then w i else none
  intro a ha
  by_contra ne
  have has : ∃ i, d i ≠ none := ⟨a, by simpa [d, ha] using ne⟩
  obtain ⟨i,j,k,c,b,row,hi,hj,hk,u,v⟩ :=
    good d (by intro i h; simp [d,h]) has
  have hp := plant i j k c b row
  have hw := works i j k c b row
  simp [hi,hj,hk,fits,inside,phase] at hp
  simp [d,hi,hj,hk] at u v
  rcases v with ⟨p,q⟩ | ⟨p,q⟩ <;>
    simp [fits,inside,phase,u,p,q] at hw <;> simp_all

/-- One row testing each of the two possible deviations with two
    reference neighbours. No assumption on the row of the other colour
    is needed to rule out the reference itself. -/
def Tests (R : Rows V) (z : V → Col) :=
  ∀ i, z i ≠ none → ∀ c, ∃ j k b, R i j k c b ∧ z j = none ∧ z k = none

theorem support {R : Rows V} {z w : V → Col}
    (good : Exposes R z) (tests : Tests R z)
    (plant : Covers R z) (works : Covers R w) :
    ∀ i, w i = none ↔ z i = none := by
  have eq := outside good plant works
  intro i
  refine ⟨?_, eq i⟩
  intro hi
  cases h : z i with
  | none => rfl
  | some c =>
    obtain ⟨j,k,b,row,hj,hk⟩ := tests i (by simp [h]) c
    have hp := plant i j k c b row
    have hw := works i j k c b row
    simp [fits,inside,phase,h,hj,hk] at hp
    simp [fits,inside,phase,hi,eq j hj,eq k hk] at hw
    simp_all

theorem unique {R : Rows V} {z w : V → Col}
    (good : Exposes R z) (tests : Tests R z) (plant : Covers R z)
    (rigid : ∀ i j k c b, R i j k c b → phase c (z i) (z j) (z k) = b)
    (works : Covers R w) : w = z := by
  have eq := support good tests plant works
  funext i
  cases h : w i with
  | none => exact (eq i).mp h |>.symm
  | some c =>
    obtain ⟨j,k,b,row,hj,hk⟩ := tests i (by intro hi; have hh := (eq i).mpr hi; simp [h] at hh) c
    have hp := rigid i j k c b row
    have hw := works i j k c b row
    simp [fits,inside,phase,h,(eq j).mpr hj,(eq k).mpr hk] at hw
    have hb : b = true := by simpa [eq_comm] using hw
    simp [phase,hj,hk,hb] at hp
    exact hp.symm

/-- Count the rows refuting the reference per option. -/
theorem detect {z : Col} {deg : ℕ} {errors : Bool → ℕ}
    (big : 12 < deg) (low : z = none → ∀ c, errors c ≤ 6)
    (high : ∀ c, z = some c → deg ≤ errors c + 6) :
    (∃ c, deg < 2 * errors c) ↔ z ≠ none := by
  constructor
  · rintro ⟨c, hc⟩ h
    have := low h c
    omega
  · intro ne
    cases h : z with
    | none => contradiction
    | some c =>
      have := high c h
      exact ⟨c, by omega⟩

/-- The target tests in an entire deterministic run. On sources with the
    same supplied summary the unique active word is the hidden index. A
    failed equality test supplies just one bit of information. -/
inductive Run (A B : Type) where
| stop (b : B)
| check (x : A) (yes no : Run A B)

namespace Run
variable {A B : Type} [DecidableEq A]

def result (x : A) : Run A B → B
| stop b => b
| check y yes no => if x = y then result x yes else result x no

def missed : Run A B → B
| stop b => b
| check _ _ no => missed no

def attempts : Run A B → Finset A
| stop _ => ∅
| check y _ no => insert y (attempts no)

def budget : Run A B → ℕ
| stop _ => 0
| check _ _ no => budget no + 1

theorem size (r : Run A B) : #(attempts r) ≤ budget r := by
  induction r with
  | stop => simp [budget, attempts]
  | check y _ no _ ih =>
    exact (card_insert_le y (attempts no)).trans (Nat.succ_le_succ ih)

theorem identical (r : Run A B) (x : A) (h : x ∉ attempts r) :
    result x r = missed r := by
  induction r with
  | stop => rfl
  | check y _ no _ ih =>
    simp only [attempts, mem_insert, not_or] at h
    simpa only [result, h.1, if_false, missed] using ih h.2

/-- If the output is a prohibition, take losers to be exactly its
    matching targets. No assumption on which eligible edge is selected. -/
theorem fail (r : Run A B) (losers : B → Finset A)
    (enough : ∀ b, budget r < #(losers b)) :
    ∃ x, x ∈ losers (result x r) := by
  have h : ¬ losers (missed r) ⊆ attempts r :=
    fun sub => (not_lt_of_ge ((card_le_card sub).trans (size r))) (enough _)
  obtain ⟨x,mem,notin⟩ := not_subset.mp h
  exact ⟨x, (identical r x notin).symm ▸ mem⟩

/-- For the entire solver, even allowing an untested final guess. -/
theorem found (r : Run A A) (wins : Finset A)
    (ok : ∀ x ∈ wins, result x r = x) : #wins ≤ budget r + 1 := by
  have sub : wins ⊆ insert (missed r) (attempts r) := by
    intro x hx
    by_cases h : x ∈ attempts r
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (Or.inl ((ok x hx).symm.trans (identical r x h)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (size r)))

end Run

#print axioms Run.fail
#print axioms Run.found

#print axioms samePair
#print axioms outside
#print axioms support
#print axioms unique
#print axioms detect
end ParityTrade
