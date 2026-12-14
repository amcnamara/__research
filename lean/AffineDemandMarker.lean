import Std

namespace AffineDemandMarker

/-- A legal residue word cannot vanish at both primes at one address. -/
def covered (r : Int) : Prop := r % 3 ≠ 0 ∨ r % 5 ≠ 0

theorem residue (r : Int) : covered r ↔ r % 15 ≠ 0 := by
  unfold covered
  omega

theorem binary (x : Int) (lo : 0 ≤ x) (hi : x < 15) :
    (∀ u : Int, 2 ≤ u → u < 15 → covered (x-u)) ↔ (x = 0 ∨ x = 1) := by
  constructor
  · intro h
    by_cases b : 2 ≤ x
    · have k := (residue _).mp (h x b hi)
      omega
    · omega
  · intro h u hu top
    rw [residue]
    omega

theorem clauseLaw (a b c : Int) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    covered (a+b+c) ↔ (a = 1 ∨ b = 1 ∨ c = 1) := by
  rw [residue]
  omega

theorem reserve (x b : Int) (hx : x = 0 ∨ x = 1) (hb : b = 0 ∨ b = 1) :
    covered (x-6) ∧ (covered (x+b-1) ↔ x = b) ∧
    (x+b-1-(x-6)) % 3 = (0-(1-b)) % 3 ∧
    (x+b-1-(x-6)) % 5 = (1-(1-b)) % 5 := by
  rw [residue,residue]
  omega

/-- Leaving the other arm unchanged loses the forced value for one sign. -/
theorem half (x b : Int) (hx : x = 0 ∨ x = 1) (hb : b = 0 ∨ b = 1) :
    (((x+b-1) % 3 ≠ 0 ∨ (x-6) % 5 ≠ 0) ↔ (x = 0 ∨ b = 1)) ∧
    (((x-6) % 3 ≠ 0 ∨ (x+b-1) % 5 ≠ 0) ↔ (x = 1 ∨ b = 0)) := by
  omega

/-- Every reply at a good public mark is a bit of a real source witness.
    Repetitions may choose different extensions. -/
theorem join {I : Type} (legal : (I → Bool) → Prop)
    (answer : I → Bool) (real : I → Bool → Prop)
    (sound : ∀ i b, real i b → ∃ x, legal x ∧ x i = b)
    (unique : ∃ x, legal x ∧ ∀ y, legal y → y = x) (all : ∀ i, real i (answer i)) :
    legal answer := by
  obtain ⟨x,hx,huniq⟩ := unique
  have hit : answer = x := by
    funext i
    obtain ⟨y,hy,eq⟩ := sound i _ (all i)
    rw [huniq y hy] at eq
    exact eq.symm
  rwa [hit]

/-- The prediction condition is needed only when exactly one answer is
    feasible. An arbitrary Boolean return works at a genuine branch. -/
theorem adapt (next : Bool → Prop) (answer : Bool)
    (some : ∃ b, next b)
    (force : ∀ b, next b → ¬next (!b) → answer = b) :
    next answer := by
  obtain ⟨b,h⟩ := some
  by_cases opp : next (!b)
  · have cases : answer = b ∨ answer = !b := by cases b <;> cases answer <;> decide
    rcases cases with eq|eq
    · rwa [eq]
    · rwa [eq]
  · rwa [force b h opp]

#print axioms residue
#print axioms binary
#print axioms clauseLaw
#print axioms reserve
#print axioms half
#print axioms join
#print axioms adapt

end AffineDemandMarker
