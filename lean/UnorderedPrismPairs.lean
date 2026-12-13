import Std

/- The order of one side of a whole-bundle link may be chosen after parsing. -/
namespace UnorderedPrismPairs

def parity : List Bool → Bool
  | [] => false
  | a::t => a ^^ parity t

theorem links (x z : List Bool) (h : x.length = z.length) :
    parity (List.zipWith xor x z) = (parity x ^^ parity z) ∧
    List.zipWith xor x (List.zipWith xor x z) = z := by
  induction x generalizing z with
  | nil => cases z <;> simp_all [parity]
  | cons a xs ih =>
    cases z with
    | nil => simp at h
    | cons b ys =>
      have k := ih ys (Nat.succ.inj h)
      simp only [List.zipWith, parity, k.1, k.2, List.cons.injEq, and_true]
      generalize parity xs = p
      generalize parity ys = q
      cases a <;> cases b <;> cases p <;> cases q <;> decide

/-- A full link fixes all partners. Exactly the XOR of total parities is needed. -/
theorem partner (x z : List Bool) (h : x.length = z.length) (q : Bool) :
    (∃ y : List Bool, (y.length = x.length ∧ List.zipWith xor x y = z ∧ parity y = q) ∧
      ∀ u : List Bool, u.length = x.length ∧ List.zipWith xor x u = z ∧ parity u = q → u = y) ↔ parity z = (parity x ^^ q) := by
  constructor
  · rintro ⟨y,⟨hy,hz,hq⟩,_⟩
    rw [← hz, (links x y hy.symm).1, hq]
  · intro hq
    refine ⟨List.zipWith xor x z, ⟨?_, (links x z h).2, ?_⟩, ?_⟩
    · simp [List.length_zipWith, h]
    · rw [(links x z h).1, hq, ← Bool.xor_assoc, Bool.xor_self]
      simp
    · rintro y ⟨hy,hz,_⟩
      rw [← hz, (links x y hy.symm).2]

theorem tap (x z : List Bool) (h : x.length = z.length) (a b p : Bool) :
    (parity x ^^ parity (List.zipWith xor x z) ^^ a ^^ b) = p ↔
    b = (a ^^ p ^^ parity z) := by
  rw [(links x z h).1]
  generalize parity x = u
  generalize parity z = v
  cases u <;> cases v <;> cases a <;> cases b <;> cases p <;> decide

/-- Replacing the first side by any parity-preserving word preserves both
    absolute parities after recomputing its partner. -/
theorem align (old next z : List Bool) (h₁ : old.length = z.length)
    (h₂ : next.length = z.length) (same : parity next = parity old) :
    parity (List.zipWith xor next z) = parity (List.zipWith xor old z) ∧
    List.zipWith xor next (List.zipWith xor next z) = z := by
  exact ⟨by rw [(links next z h₂).1, (links old z h₁).1, same], (links next z h₂).2⟩

/-- 45 per free bundle for the pinned stars and 75R per potentially
    unaligned bundle. T full links and one tap. -/
theorem registered (V N T R P C : Nat)
    (size : 38*(V+1) ≤ N) (count : T = 2+4*V) (strength : 19 ≤ R)
    (pivots : 2*P = 7*(N*R) + 6*N) (price : C ≤ 45*N+75*((T+1)*R)) :
    16*C < 45*P := by
  have h : 19*(T+1) ≤ 2*N := by omega
  have a := Nat.mul_le_mul_right R h
  rw [Nat.mul_assoc, Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_left N strength
  rw [Nat.mul_comm N 19] at b
  omega

#print axioms partner
#print axioms tap
#print axioms align
#print axioms registered
end UnorderedPrismPairs
