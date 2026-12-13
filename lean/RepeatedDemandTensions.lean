import ClusterTensionSigns

namespace RepeatedDemandTensions
open ClusterTensionSigns

variable {E V : Type}

def repeated (a b : E → V) (m : Int) (all : Bool) : Prop :=
  ∃ (z r : E → Int) (t : Int), gradient a b z ∧
    (-m ≤ t ∧ t ≤ m ∧ t ≠ 0) ∧
    ∀ e, (-m ≤ z e ∧ z e ≤ m) ∧ (-m ≤ r e ∧ r e ≤ m) ∧
      (2*r e-t-z e) % 5 = 0 ∧ (all = true → z e ≠ 0 ∧ r e ≠ 0)

theorem fullTwo (a b : E → V) : repeated a b 2 true ↔ proper a b := by
  constructor
  · rintro ⟨z, r, t, ⟨c, hc⟩, _, h⟩
    refine ⟨c, fun e => ?_⟩
    have lim := (h e).1
    have nz := ((h e).2.2.2 rfl).1
    specialize hc e
    omega
  · rw [← fullIff]
    rintro ⟨z, ⟨c, hc⟩, hz⟩
    refine ⟨fun e => if z e = 1 then 1 else 2, z, 1, ⟨c, fun e => ?_⟩,
      by decide, fun e => ?_⟩
    · specialize hc e
      rcases hz e with g | g <;> simp [g] <;> omega
    · rcases hz e with g | g <;> simp [g] <;> decide

theorem fullThree (a b : E → V) : repeated a b 3 true :=
  ⟨fun _ => 3, fun _ => 2, 1, ⟨fun _ => 0, fun _ => by rfl⟩,
   by decide, fun _ => by dsimp; decide⟩

theorem partialTwo (a b : E → V) : repeated a b 2 false :=
  ⟨fun _ => 0, fun _ => -2, 1, ⟨fun _ => 0, fun _ => by rfl⟩,
   by decide, fun _ => by dsimp; decide⟩

theorem noReverse (first second : Int) (s : first = 1 ∨ first = -1)
    (t : second = 1 ∨ second = -1) :
    (2 * 0 - first * second - 2) % 5 ≠ 0 := by
  rcases s with rfl | rfl <;> rcases t with rfl | rfl <;> decide

theorem multiplicity (x y : Int) (hx : -3 ≤ x ∧ x ≤ 3)
    (hy : -3 ≤ y ∧ y ≤ 3) (a : (x-y)%3 = 0) (b : (x-y)%5 = 0) :
    x = y := by omega

theorem repeatedMarker (count weight k b a : Int) (unit : a = 1 ∨ a = -1)
    (bits : 0 ≤ k ∧ k ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1)
    (budget : 60*weight ≤ count ∧ count ≤ 60*weight+13)
    (q3 : (count + a*(b+k) - (if a = 1 then 0 else 13))%3 = 0)
    (q5 : (count + a*(b+k) - (if a = 1 then 0 else 13))%5 = 0) :
    b = k ∧ count = 60*weight + (if a = 1 then 13*k else 13*(1-k)) := by
  rcases unit with rfl | rfl <;> simp at q3 q5 ⊢ <;> omega

#print axioms fullTwo
#print axioms fullThree
#print axioms partialTwo
#print axioms noReverse
#print axioms multiplicity
#print axioms repeatedMarker

end RepeatedDemandTensions
