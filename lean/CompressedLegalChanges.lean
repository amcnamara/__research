import CorrectedCutsOnLightSections

/- The two words vary over a disjoint union of affine sections.
Only their difference is observed. Each physical output bit on
a given section is multilinear, with one common degree cap. -/
namespace CompressedLegalChanges

open LightSections

variable {A B I J : Type*} [DecidableEq A] {d : ℕ}

def observe (tests : J → Finset I) (x : I → Bit) : J → Bit :=
  fun j => ∑ i ∈ tests j, x i

theorem stable (tests : J → Finset I) (F : Finset A → I → Bit)
    (degree : ∀ i, Low d (fun S => F S i))
    (agree : ∀ S : Finset A, S.card ≤ d → observe tests (F S) = observe tests (F ∅)) :
    ∀ S : Finset A, observe tests (F S) = observe tests (F ∅) := by
  intro S
  funext j
  have H : Low d (fun T => observe tests (F T) j) :=
    Low.linear (fun i T => F T i) degree (tests j)
  have H' := H.plus (Low.constant d (-observe tests (F ∅) j))
  have zero := H'.onBall (fun T ht => by rw [agree T ht, add_neg_cancel])
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact zero S)

/-- A zero compressed label may be discarded only if every tested
    raw value on that fibre is zero. This certifies the whole fibre,
    even for a promise requiring success only on unequal pairs. -/
theorem safe (tests : J → Finset I) (F : B → Finset A → I → Bit)
    (degree : ∀ b i, Low d (fun S => F b S i))
    (agree : ∀ b (S : Finset A), S.card ≤ d →
      observe tests (F b S) = observe tests (F b ∅))
    (checked : ∀ b, observe tests (F b ∅) = 0 →
      ∀ S : Finset A, S.card ≤ d → F b S = 0) (b : B) (S : Finset A)
    (live : F b S ≠ 0) :
    observe tests (F b S) ≠ 0 ∧
      ∃ b', observe tests (F b S) = observe tests (F b' ∅) := by
  have h := stable tests (F b) (degree b) (agree b) S
  refine ⟨fun hz => live ?_,b,h⟩
  funext i
  exact (degree b i).onBall (fun T ht =>
    congrFun (checked b (h.symm.trans hz) T ht) i) S

theorem missedTerm (T : Finset A) (size : T.card = d + 1) :
    ∃ f : Finset A → Bit, Low (d + 1) f ∧
      (∀ S : Finset A, S.card ≤ d → f S = 0) ∧ f T = 1 := by
  refine ⟨_, Low.term T 1 size.le, ?_, if_pos (Finset.Subset.refl T)⟩
  intro S h
  exact if_neg (fun h' => Nat.not_succ_le_self d
    (size.ge.trans ((Finset.card_le_card h').trans h)))

#print axioms CompressedLegalChanges.stable
#print axioms CompressedLegalChanges.safe
#print axioms CompressedLegalChanges.missedTerm

end CompressedLegalChanges
