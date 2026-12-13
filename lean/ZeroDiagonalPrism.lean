import CubicPrismActivation

/-!
One rank test for the whole regular syndrome decoder. The parity and
TwoColumns definitions are shared with the forced-label proof.
-/
open CubicPrismActivation

namespace ZeroDiagonalPrism
variable {ι : Type}

theorem doubleSum (xs : List ι) (M : Matrix ι) (sym : ∀ i j, M i j = M j i) :
    parity xs (fun i => parity xs (M i)) = parity xs (fun i => M i i) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h : (fun i => parity (a :: xs) (M i)) =
        (fun i => xor (M a i) (parity xs (M i))) := by
      funext i
      rw [parity, sym i a]
    rw [parity, h, parityXor xs (M a) (fun i => parity xs (M i)), ih, parity, parity]
    cases M a a <;> cases parity xs (M a) <;>
      cases parity xs (fun i => M i i) <;> decide

theorem quadratic (xs : List ι) (e : ι → Bool) (M : Matrix ι)
    (sym : ∀ i j, M i j = M j i) :
    parity xs (fun i => e i && parity xs (fun j => e j && M j i)) =
        parity xs (fun i => e i && M i i) := by
  let F : Matrix ι := fun i j => e i && (e j && M j i)
  have swap : ∀ i j, F i j = F j i := by
    intro i j
    unfold F
    rw [sym i j]
    cases e i <;> cases e j <;> rfl
  have h : (fun i => e i && parity xs (fun j => e j && M j i)) =
      fun i => parity xs (F i) := by
    funext i
    cases bit : e i with
    | true => simp [F,bit]
    | false =>
      rw [Bool.false_and]
      exact (parityZero _ _ (fun j _ => by simp [F,bit])).symm
  rw [h,doubleSum xs F swap]
  congr 1
  funext i
  unfold F
  cases e i <;> rfl

structure Cubic (T : Cube ι) : Prop where
  swap : ∀ i j k, T i j k = T j i k
  last : ∀ i j k, T i j k = T i k j
  pair : ∀ i j, T i i j = T i j j

theorem rowIdentity (xs : List ι) (e : ι → Bool) (T : Cube ι) (ok : Cubic T)
    (i : ι) :
    parity xs (fun k => e k && contract xs e T i k) = contract xs e T i i := by
  have h : (fun k => e k && contract xs e T i k) =
      (fun k => e k && parity xs (fun j => e j && T i j k)) := by
    funext k
    rw [contractedRow ok.swap]
    rfl
  rw [h,quadratic xs e (T i) (ok.last i)]
  unfold contract
  congr 1
  funext j
  rw [ok.swap j i i, ok.last i j i, ok.pair]

theorem obstruction (xs : List ι) (e : ι → Bool) (T : Cube ι) (ok : Cubic T) :
    parity xs (fun i => e i && contract xs e T i i) =
      parity xs (fun i => e i && T i i i) := by
  apply quadratic xs e (fun j i => T j i i)
  intro i j
  rw [← ok.pair i j, ok.swap j i i, ok.last i j i]

/-- Any nonzero row with zero diagonal gives two columns immediately.
Otherwise the two weighted parities differ and give a named witness. -/
theorem rankPair (xs : List ι) (e : ι → Bool) (M : Matrix ι)
    (sym : ∀ i j, M i j = M j i)
    (diagonal : ∀ i, parity xs (fun k => e k && M i k) = M i i)
    (zero : parity xs (fun i => e i && M i i) = false)
    (live : ∃ i, Active M i) : TwoColumns M := by
  obtain ⟨i, r, hr⟩ := live
  have edge : M i r = true := (sym i r).trans hr
  cases bit : M i i with
  | false =>
    refine ⟨i,r,⟨r,hr⟩,⟨i,edge⟩,i,?_⟩
    rw [bit,edge]
    rfl
  | true =>
    have diff : parity xs (fun j => xor (e j && M i j) (e j && M j j)) = true := by
      rw [parityXor xs (fun j => e j && M i j) (fun j => e j && M j j),
          diagonal i, bit, zero]
      rfl
    obtain ⟨j,_,on⟩ := parityHit _ _ diff
    have hj : Active M j := by
      cases b : M i j with
      | true => exact ⟨i,b⟩
      | false =>
        refine ⟨j,?_⟩
        cases c : M j j with
        | true => rfl
        | false => simp [b,c] at on
    refine ⟨i,j,⟨r,hr⟩,hj,j,?_⟩
    rw [sym j i]
    cases h : e j <;> simp [h] at on
    simpa using on

theorem everyContraction (xs : List ι) (e : ι → Bool) (T : Cube ι) (ok : Cubic T)
    (off : ∀ i, T i i i = false) (live : ∃ i, Active (contract xs e T) i) :
    TwoColumns (contract xs e T) := by
  apply rankPair xs e _ _ (rowIdentity xs e T ok) _ live
  · intro i j
    unfold contract
    congr 1
    funext k
    rw [ok.last k i j]
  · rw [obstruction xs e T ok]
    exact parityZero _ _ (fun i _ => by simp [off])

#print axioms doubleSum
#print axioms quadratic
#print axioms rowIdentity
#print axioms obstruction
#print axioms rankPair
#print axioms everyContraction

end ZeroDiagonalPrism
