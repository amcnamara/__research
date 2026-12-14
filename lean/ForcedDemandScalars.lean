import Std

namespace ForcedDemandScalars

/-- Error bound after transforming the fixed tag test. -/
theorem margins (Q r : Nat) (large : 1024 ≤ Q) (small : 32*r ≤ Q+32) :
    56*r < 2*Q ∧ 30*r < Q ∧ 4*15*r < 2*Q := by omega

theorem room (B W : Nat) (width : 100*W = B) (large : 450 ≤ B) :
    15*(2*W + 4*W + 3) ≤ B := by omega

def coeff (q s z c : Nat) : Bool := (s + z*c) % q != 0

def hits (q s z : Nat) : List Nat :=
  ((List.range q).drop 1).filter (fun i => !coeff q s z i)

theorem copied :
    (∀ s z : Fin 3, s.val ≠ 0 → (hits 3 s.val z.val).length =
       if z.val = 0 then 0 else 1) ∧
    (∀ s z : Fin 5, s.val ≠ 0 → (hits 5 s.val z.val).length =
       if z.val = 0 then 0 else 1) := by decide

theorem eachNecessary :
    (∀ s c : Fin 3, s.val ≠ 0 → c.val ≠ 0 →
       [1,2].any (fun z => hits 3 s.val z == [c.val])) ∧
    (∀ s c : Fin 5, s.val ≠ 0 → c.val ≠ 0 →
       [1,2,3,4].any (fun z => hits 5 s.val z == [c.val])) := by decide

def choices (x y : Nat) : List (Nat × Nat) :=
  ([1,2].flatMap fun s => [1,2,3,4].map (Prod.mk s)).filter (fun p =>
    (p.2 != y) && (p.2 != 2*y%5) && (p.1 != x || y != 0))

theorem four :
    ∀ x : Fin 3, ∀ y : Fin 5, x.val ≠ 0 ∨ y.val ≠ 0 →
      (choices x.val y.val).length = 4 ∧ (choices x.val y.val).Nodup := by
  set_option maxRecDepth 5000 in
    decide

/-- An affine singleton is already possible when the old positions are
known. In the homogeneous lower bound the alternatives are four nonzero
scalings of a nonzero word, or a full line in the projection kernel. -/
theorem atLeastFour {A : Type} (valid : A → Prop)
    (live : Prop)
    (scalings : live → ∃ f : Fin 4 → A, (∀ i, valid (f i)) ∧
        ∀ i j, f i = f j → i = j)
    (free : ¬live → ∃ f : Fin 5 → A, (∀ i, valid (f i)) ∧
        ∀ i j, f i = f j → i = j) :
    ∃ f : Fin 4 → A, (∀ i, valid (f i)) ∧ ∀ i j, f i = f j → i = j := by
  by_cases h : live
  · exact scalings h
  obtain ⟨f,a,b⟩ := free h
  refine ⟨fun i => f i.castSucc,fun i => a _,?_⟩
  intro i j hij
  have val := congrArg (fun x : Fin 5 => x.val) (b i.castSucc j.castSucc hij)
  exact Fin.ext val

#print axioms margins
#print axioms room
#print axioms copied
#print axioms eachNecessary
#print axioms four
#print axioms atLeastFour
end ForcedDemandScalars
