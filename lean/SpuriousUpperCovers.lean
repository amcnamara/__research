import Std

namespace SpuriousUpperCovers

def covered (w : Int) := w % 3 ≠ 0 ∨ w % 5 ≠ 0

theorem guards (b j : Int) (hb : b=0 ∨ b=1) (lo : 2 ≤ j) (hi : j ≤ 14) :
    let x := b-1
    covered (x-j+1) ∧ covered (x-6+1) ∧ covered (x+b-1+1) := by
  unfold covered
  omega

/-- Number of negative literals suffices when the source vector is constant. -/
theorem clause (b k : Int) (hb : b=0 ∨ b=1) (lo : 0 ≤ k) (hi : k ≤ 3) :
    let x := b-1
    let s := (3-k)*x + k*(1-x)
    covered (s+1) ∧ covered (s+11) := by
  rcases hb with rfl | rfl <;> unfold covered <;>
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.mul_zero] <;> omega

/-- The two arms can use independent extensions on opposite parts.
The first meets every old position by interpolation, the second is
required to hit only the padding sites. -/
theorem splitCover {I A B : Type} (old : I → Prop)
    (zero one : A) (nil : B) (diff : one ≠ zero)
    (first : (I → A) → Prop) (second : (I → B) → Prop)
    (interpolate : ∀ target : I → A, ∃ f, first f ∧ ∀ i, old i → f i = target i)
    (pads : ∃ g, second g ∧ ∀ i, ¬ old i → g i ≠ nil) :
    ∃ f g, first f ∧ second g ∧ ∀ i, f i ≠ zero ∨ g i ≠ nil := by
  obtain ⟨f,hf,e⟩ := interpolate (fun _ => one)
  obtain ⟨g,hg,hp⟩ := pads
  refine ⟨f,g,hf,hg,?_⟩
  intro i
  by_cases h : old i
  · left
    rw [e i h]
    exact diff
  · exact Or.inr (hp i h)

/-- The prescribed upper count never truncates the d coefficients
needed to interpolate the source positions. -/
theorem enough (d m h : Nat) (hd : 66 ≤ d) (hm : 4000 ≤ m) (hh : h ≤ d+1) :
    d * (99*m/100) + h ≤ 31*(256*d*m)/4000 := by
  have h1 := Nat.mul_le_mul_left d (show 99*m/100 ≤ m by omega)
  have h2 := Nat.mul_le_mul_left d hm
  rw [Nat.mul_comm d 4000] at h2
  rw [Nat.mul_assoc 256 d m]
  omega

#print axioms guards
#print axioms clause
#print axioms splitCover
#print axioms enough

end SpuriousUpperCovers
