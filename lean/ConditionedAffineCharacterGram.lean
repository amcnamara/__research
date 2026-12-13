import Std

/-!
Projecting normalized forms to a common circulation direction gives an
additive offset for each pair in that class. A common affine lift on three
owners suffices for alignment. No simultaneous global lift is used.
-/
namespace ConditionedAffineCharacterGram

variable {I C : Type}

def Aligned (q : Int) (classOf : I → C) (d : I → I → Int) : Prop :=
  ∀ i j k, classOf i = classOf j → classOf i = classOf k →
    ∃ x y z r s t : Int, d i j = x-y+q*r ∧ d i k = x-z+q*s ∧ d j k = y-z+q*t

theorem commonOffsets (q : Int) (classOf : I → C) (d : I → I → Int)
    (ref : C → I) (rep : ∀ c, classOf (ref c) = c)
    (triple : Aligned q classOf d) :
    ∃ offset : I → Int, ∀ i j, classOf i = classOf j →
        ∃ z : Int, d i j = offset i - offset j + q*z := by
  refine ⟨fun i => d i (ref (classOf i)), ?_⟩
  intro i j eq
  obtain ⟨x,y,v,r,s,t,ij,ik,jk⟩ :=
    triple i j (ref (classOf i)) eq (rep (classOf i)).symm
  refine ⟨r-s+t, ?_⟩
  dsimp only
  rw [← eq, Int.mul_add, Int.mul_sub]
  omega

def delta [DecidableEq C] (a j : C) : Int := if j = a then 1 else 0

theorem deltaSum [DecidableEq C] (xs : List C) (a : C) (clean : xs.Nodup) :
    (xs.map (delta a)).sum = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨apart, nodup⟩ := List.nodup_cons.mp clean
    by_cases h : x = a
    · subst x
      rw [List.map_cons, List.sum_cons, ih nodup]
      simp [delta, apart]
    · rw [List.map_cons, List.sum_cons, ih nodup]
      simp [delta, h, Ne.symm h]

def centered [DecidableEq C] (q : Int) (a j : C) : Int := q*delta a j - 1

theorem dotIdentity [DecidableEq C] (q : Int) (a b : C) (xs : List C) :
    (xs.map fun j => centered q a j * centered q b j).sum =
        q*q*delta a b*(xs.map (delta b)).sum -
        q*(xs.map (delta a)).sum - q*(xs.map (delta b)).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have e : centered q a x * centered q b x =
          q*q*delta a b*delta b x - q*delta a x - q*delta b x + 1 := by
      by_cases hb : x = b
      · subst x
        by_cases ha : b = a
        · simp [centered, delta, ha, Int.mul_sub, Int.sub_mul]
          omega
        · simp [centered, delta, ha, Int.mul_sub, Int.sub_mul]
      · simp [centered, delta, hb, Int.mul_sub, Int.sub_mul]
        omega
    simp only [List.map_cons, List.sum_cons, e, ih, List.length_cons, Int.mul_add]
    omega

theorem simplexDot [DecidableEq C] (a b : C) (xs : List C)
    (ha : a ∈ xs) (hb : b ∈ xs) (clean : xs.Nodup) (q : Int)
    (size : (xs.length : Int) = q) :
    (xs.map fun j => centered q a j * centered q b j).sum = q*q*delta a b-q := by
  rw [dotIdentity, deltaSum xs a clean, deltaSum xs b clean, size, if_pos ha, if_pos hb]
  simp only [Int.mul_one]
  omega

theorem opposite (k b w s t : Int) (bits : 0 ≤ k ∧ k ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1)
    (weight : 0 ≤ w ∧ w ≤ 13)
    (three : b+w+k = 3*s) (five : b+w+k = 5*t) : b = k := by
  omega

#print axioms commonOffsets
#print axioms deltaSum
#print axioms dotIdentity
#print axioms simplexDot
#print axioms opposite

end ConditionedAffineCharacterGram
