import ZeroDiagonalPrism

/-!
A local repair that preserves the cubic checks, pair margins and marker
while killing a slice. The list xs is the support of a binary encoder row.
-/

open CubicPrismActivation
namespace CorrectingACubicProjection
variable {ι B : Type} {P : Blocks ι B} {T : Cube ι}

def slice (xs : List ι) (T : Cube ι) : Matrix ι :=
  fun i j => parity xs (fun k => T k i j)

def fixSlice (T : Cube ι) (u : ι → Bool) (A : Matrix ι) : Cube ι :=
  fun i j k => xor (T i j k)
    (xor (u i && A j k) (xor (u j && A i k) (u k && A i j)))

theorem blockRow [DecidableEq ι] {A : Matrix ι} (ok : Legal P A) (i : ι) (b : B) :
    parity (P.labels b) (A i) = A i i := by
  obtain ⟨c, hc⟩ := P.covers i
  rw [ok.balance i b c]
  have off : ∀ j ∈ P.labels c, j ≠ i → A i j = false :=
    fun j hj h => ok.zero i j (P.exclusive c i j hc hj (Ne.symm h))
  cases e : A i i with
  | true => exact parityOne _ _ i (P.distinct c) hc e off
  | false =>
    apply parityZero
    intro j hj
    by_cases h : j = i
    · exact h.symm ▸ e
    · exact off j hj h

theorem self [DecidableEq ι] (xs : List ι) (ok : LegalCube P T) (i : ι) :
    parity xs (slice xs T i) = slice xs T i i := by
  have pair : ∀ j k, T j j k = T j k k := by
    intro j k
    obtain ⟨c, _⟩ := P.covers j
    rw [(ok.slices j).symm j k, ← blockRow (ok.slices j) k c]
    rw [ok.swap j k j]
    exact (blockRow (ok.slices k) j c).symm.trans (by
      simp only [show T k j = T j k from funext (ok.swap k j)])
  have cubic : ZeroDiagonalPrism.Cubic T := ⟨ok.swap,fun j => (ok.slices j).symm,pair⟩
  simpa [contract,slice] using
    ZeroDiagonalPrism.rowIdentity xs (fun _ => true) T cubic i

private theorem scale (xs : List ι) (f : ι → Bool) (b : Bool) :
    parity xs (fun i => f i && b) = (parity xs f && b) := by
  cases b with
  | true => simp
  | false => exact (parityZero _ _ (fun i _ => by simp)).trans (by simp)

theorem sumFix (xs : List ι) (u : ι → Bool) (A : Matrix ι)
    (sym : ∀ i j, A i j = A j i) (zero : ∀ i, parity xs (A i) = false)
    (i j : ι) :
    slice xs (fixSlice T u A) i j =
      xor (slice xs T i j) (parity xs u && A i j) := by
  have vanish (r : ι) (b : Bool) :
      parity xs (fun k => b && A k r) = false := by
    have h : (fun k => b && A k r) = fun k => A r k && b := by
      funext k
      rw [sym k r, Bool.and_comm]
    rw [h, scale, zero]
    rfl
  unfold slice fixSlice
  rw [parityXor, parityXor, parityXor, scale, vanish, vanish]
  simp

/-- The two uses of the support condition prevent new conflicts involving
    an active label of u. No regularity of the other labels is required. -/
theorem correct [DecidableEq ι] (xs : List ι) (u : ι → Bool) (ok : LegalCube P T)
    (diag : ∀ i, slice xs T i i = false)
    (odd : parity xs u = true) (even : ∀ b, parity (P.labels b) u = false)
    (safe : ∀ i j, P.conflict i j → ∀ k,
      (u i && slice xs T k j) = false ∧ (u j && slice xs T k i) = false) :
    let Q := fixSlice T u (slice xs T)
    LegalCube P Q ∧ (∀ i j, Q i j j = T i j j) ∧
      (∀ i j, slice xs Q i j = false) := by
  let A := slice xs T
  let Q := fixSlice T u A
  have legal : Legal P A := by
    simpa [contract, A, slice] using legalContraction ok.slices xs (fun _ => true)
  have first (i j k : ι) : Q i j k = Q j i k := by
    unfold Q fixSlice
    rw [ok.swap i j k, legal.symm i j]
    have perm (a b c : Bool) : xor a (xor b c) = xor b (xor a c) := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [perm (u i && A j k) (u j && A i k)]
  have last (i j k : ι) : Q i j k = Q i k j := by
    unfold Q fixSlice
    rw [(ok.slices i).symm j k, legal.symm j k]
    rw [Bool.xor_comm (u j && A i k) (u k && A i j)]
  have pair (i j : ι) : Q i j j = T i j j := by
    change xor (T i j j) (xor (u i && slice xs T j j)
      (xor (u j && A i j) (u j && A i j))) = _
    simp [diag]
  have block (i j : ι) (b : B) : parity (P.labels b) (Q i j) = T i j j := by
    have perm : Q i j = fun k => Q k i j :=
      funext fun k => (last i j k).trans (first i k j)
    rw [perm]
    change slice (P.labels b) (fixSlice T u A) i j = _
    have off (r : ι) := (blockRow legal r b).trans (diag r)
    rw [sumFix _ _ _ legal.symm off, even]
    have perm' : (fun k => T k i j) = T i j :=
      funext fun k => (ok.swap k i j).trans ((ok.slices i).symm k j)
    simp only [slice, perm', Bool.false_and, Bool.xor_false]
    exact blockRow (ok.slices i) j b
  refine ⟨⟨?_,first⟩,pair,?_⟩
  · intro k
    refine ⟨last k,?_,fun i b c => (block k i b).trans (block k i c).symm⟩
    intro i j conflict
    obtain ⟨one, two⟩ := safe i j conflict k
    change (u i && A k j) = false at one
    change (u j && A k i) = false at two
    change Q k i j = false
    unfold Q fixSlice
    rw [(ok.slices k).zero i j conflict, legal.zero i j conflict, one, two]
    simp
  · intro i j
    have off (r : ι) := (self xs ok r).trans (diag r)
    change slice xs (fixSlice T u A) i j = false
    rw [sumFix xs u A legal.symm off, odd]
    simp [A]

#print axioms blockRow
#print axioms self
#print axioms sumFix
#print axioms correct
end CorrectingACubicProjection
