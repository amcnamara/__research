import QuadraticJoinCentroid

/-! The subspace has dimension n, with m input coordinates. -/
namespace InvisibleBooleanActions

open QuadraticJoin

variable {n m : Nat}

private theorem cancel (a b c d : Bool)
    (h : ((a ^^ b) ^^ (c ^^ d)) = (a ^^ d)) : b = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- It suffices to close under products by coordinates and by their pair sums
    that stay in the given Boolean degree. -/
theorem commute (A C : V n → V n) (ha : Linear A) (hc : Linear C)
    (ia : ∀ x, A (A x) = A x) (ic : ∀ x, C (C x) = C x)
    (both : ∀ x, sumMap A C (sumMap A C x) = sumMap A C x) (x : V n) :
    A (C x) = C (A x) := by
  have h := both x
  unfold sumMap at h
  rw [ha, hc, ia, ic] at h
  funext j
  exact cancel (A x j) (A (C x) j) (C (A x) j) (C x j) (congrFun h j)

def leaf (B : Fin m → V n → V n) (z : V m) : Prop :=
  ∃ F : V n → Bool, (∀ x y, F (add x y) = (F x ^^ F y)) ∧
    (∃ x, F x = true) ∧ ∀ i x, F (B i x) = (z i && F x)

/-- If exhaustive left-eigenword checks all failed, each original solution
    satisfies the added equations. This only needs the evaluation law. -/
theorem force (B : Fin m → V n → V n) (good : V m → Prop)
    (failed : ∀ z, leaf B z → ¬ good z)
    (z : V m) (ok : good z) (F : V n → Bool)
    (lin : ∀ x y, F (add x y) = (F x ^^ F y))
    (eval : ∀ i x, F (B i x) = (z i && F x)) (v : V n) : F v = false := by
  cases hv : F v with
  | false => rfl
  | true => exact (failed z ⟨F, lin, ⟨v, hv⟩, eval⟩ ok).elim

/-- Passing to the quotient by a maximal stable space cannot expose a second
    stable space. Use the pullback of the proposed set along the quotient. -/
theorem delete {X Y I : Type} (prior W : X → Prop) (b : I → X → X)
    (maximal : ∀ P : X → Prop, (∀ x, P x → prior x) →
      (∀ i x, P x → P (b i x)) → ∀ x, P x → W x)
    (q : X → Y) (zero : Y) (kill : ∀ x, W x → q x = zero)
    (S : Y → Prop) (inside : ∀ x, S (q x) → prior x)
    (closed : ∀ i x, S (q x) → S (q (b i x)))
    (x : X) (found : S (q x)) : q x = zero :=
  kill x (maximal (fun v => S (q v)) inside closed x found)

#print axioms commute
#print axioms force
#print axioms delete

end InvisibleBooleanActions
