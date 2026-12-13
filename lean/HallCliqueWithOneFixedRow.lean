import HallPunctureCompanionDescent
import TwoHallRowsThroughArbitrarySwitches

namespace HallCliqueWithOneFixedRow

/-- Selected original vertices must span a rectangle. -/
def inside (G : Nat → Nat → Prop) (r c : List Bool) : Prop :=
  ∀ i j, r[i]? = some true → c[j]? = some true → G i j

def legal (n : Nat) (G : Nat → Nat → Prop) (r c : List Bool) : Prop :=
  r.length = n ∧ c.length = n ∧ inside G r c ∧ n < r.count true + c.count true

/-- x and y select the new row and column. The row has all old contacts.
The column has no old contacts. Their mutual permission is z. -/
def lifted (n : Nat) (G : Nat → Nat → Prop) (z x y : Bool) (r c : List Bool) : Prop :=
  r.length = n ∧ c.length = n ∧ inside G r c ∧
  (y = true → true ∉ r) ∧ (x = true → y = true → z = true) ∧
  n + 1 < r.count true + c.count true + x.toNat + y.toNat

theorem project {n : Nat} {G : Nat → Nat → Prop} {z x y : Bool} {r c : List Bool}
    (ok : lifted n G z x y r c) :
    (y = false ∧ legal n G r c) ∨
    (y = true ∧ z = true ∧ x = true ∧
      r = List.replicate n false ∧ c = List.replicate n true) := by
  obtain ⟨hr, hc, g, noContact, marked, many⟩ := ok
  cases y with
  | false =>
    left
    refine ⟨rfl, hr, hc, g, ?_⟩
    cases x <;> simp [Bool.toNat] at many <;> omega
  | true =>
    right
    have zero := List.count_eq_zero.mpr (noContact rfl)
    have count : c.count true ≤ c.length := List.count_le_length
    have choose : x = true := by
      cases x
      · simp [Bool.toNat] at many
        omega
      · rfl
    have full : c.count true = c.length := by
      simp [choose, Bool.toNat] at many
      omega
    refine ⟨rfl, marked choose rfl, choose, ?_, ?_⟩
    · rw [← hr]
      apply List.eq_replicate_of_mem
      intro b hb
      cases b with
      | false => rfl
      | true => exact absurd hb (noContact rfl)
    · rw [← hc]
      exact List.eq_replicate_of_mem (fun b hb => (List.count_eq_length.mp full b hb).symm)

theorem extend {n : Nat} {G : Nat → Nat → Prop} {r c : List Bool}
    (ok : legal n G r c) (z : Bool) : lifted n G z true false r c := by
  obtain ⟨a,b,h,quota⟩ := ok
  refine ⟨a,b,h,by simp,by simp,?_⟩
  simp [Bool.toNat]
  omega

theorem switch (n : Nat) (G : Nat → Nat → Prop) :
    lifted n G true true true (List.replicate n false) (List.replicate n true) := by
  refine ⟨by simp,by simp,?_,by simp,by simp,?_⟩
  · intro i j hr _
    have mem := List.mem_iff_getElem?.mpr ⟨i, hr⟩
    simp at mem
  · simp [Bool.toNat, List.count_replicate]

/-- For a family of upper corners with a common choice under a proposed cap,
a compulsory local label can be lost at all children, or a common companion
reply can be destroyed by a single move. The lower family may have any shape.
The only local labels coded here are from the designated rooted block. -/
theorem descend {C A B : Type} [Nonempty A] {v : Nat}
    (K : C → Nat) (L : A → C → Nat) (U : B → C → Nat)
    (named : A → C → Option Nat)
    (floor : ∀ a c, v + K c ≤ L a c)
    (agree : ∀ c, (∀ a, L a c ≤ v + K c) →
      (∀ a, named a c = some 124) ∨
      ∃ d, K c ≤ K d + 1 ∧ ∀ a, L a d + 1 ≤ L a c)
    (lost : ∀ c, (∀ a, named a c = some 124) →
      ∀ b, ∃ a, U b c < L a c)
    (expense : ∀ c, ∃ b, v + K c ≤ U b c) :
    ∀ c, ∃ a, v + K c < L a c := by
  apply HallPunctureCompanionDescent.an_expensive_puncture v K L floor
  intro c cap
  rcases agree c cap with same | move
  · obtain ⟨b, high⟩ := expense c
    obtain ⟨a, bad⟩ := lost c same b
    exact absurd (Nat.lt_of_le_of_lt high bad) (Nat.not_lt.mpr (cap a))
  · exact move

/-- Use the checked two-row induction on one restricted grid per original
companion setting. The extra internal cell is available in every lifted grid. -/
theorem liftedExpense {C S I W : Type} (K : C → Nat)
    (g : C → TwoHallRowsThroughArbitrarySwitches.Grid S I W)
    (atRoot : C → S)
    (laws : ∀ c, TwoHallRowsThroughArbitrarySwitches.Laws (g c))
    (price : ∀ c, (g c).base (atRoot c) = 9 + K c) :
    ∀ c, ∃ a, 11 + K c ≤ (g c).corner (atRoot c) a := by
  intro c
  obtain ⟨a,h⟩ := TwoHallRowsThroughArbitrarySwitches.peak (laws c) (s := atRoot c)
  exact ⟨a, by rw [price c] at h; omega⟩

#print axioms project
#print axioms extend
#print axioms switch
#print axioms descend
#print axioms liftedExpense

end HallCliqueWithOneFixedRow
