import Mathlib.Logic.Function.Basic
import Mathlib.Data.Finset.Card

/-!
Rows are indexed by program bits and one validity check, columns by witness
bits and a constant one. The orientation of the first column is fixed.
Filler labels have the reserve bit set. Physical bit names, the proper-CNF
encoding, and the allocation of the chart by counts are in the proof note.
-/

namespace PublicMissingSyndrome

structure Label (I J K : Type) where
  reserve : Bool
  matrix : Option I → Option J → Bool
  pad : K → Bool

variable {I J K : Type}

abbrev Program (I : Type) := I → Bool
abbrev Witness (J : Type) := J → Bool
abbrev Test (I J : Type) := Program I → Witness J → Bool

def hole : Label I J K := ⟨false, fun _ _ => false, fun _ => false⟩

inductive Word (I J K : Type) (fill : Label I J K → Prop)
  | ordinary (y : Label I J K) (ne : y ≠ hole)
  | spare (y : Label I J K) (r : y.reserve = true) (paid : fill y)
  | copy (u : Program I) (w : Witness J)

def tailBit (w : Witness J) : Option J → Bool
  | none => true
  | some j => w j

def leftBit (V : Test I J) (a u : Program I) (w : Witness J) : Option I → Bool
  | none => !V u w
  | some i => u i ^^ a i

def emit (V : Test I J) (a u : Program I) (w : Witness J) : Label I J K :=
  ⟨false, fun i j => leftBit V a u w i && tailBit w j, fun _ => false⟩

variable {fill : Label I J K → Prop} (V : Test I J) (a : Program I)

def image : Word I J K fill → Label I J K
  | .ordinary y _ => y
  | .spare y _ _ => y
  | .copy u w => emit V a u w

/-- This definition is an OR on the finite matrix used by the caller. -/
noncomputable def guide (j : J) (y : Label I J K) : Bool := by
  classical
  exact decide (y.reserve = false ∧ ∃ i, y.matrix i (some j) = true)

noncomputable def tap (j : J) : Word I J K fill → Bool
  | .ordinary y _ => guide j y
  | .spare _ _ _ => false
  | .copy _ w => w j

theorem blank_iff (u : Program I) (w : Witness J) :
    (emit V a u w : Label I J K) = hole ↔ u = a ∧ V a w = true := by
  constructor
  · intro h
    have hu : u = a := by
      funext i
      have hi := congrArg (fun x => x.matrix (some i) none) h
      simp [emit,hole,leftBit,tailBit] at hi
      exact hi
    subst u
    have ht := congrArg (fun x => x.matrix none none) h
    exact ⟨rfl, by simpa [emit,hole,leftBit,tailBit] using ht⟩
  · rintro ⟨rfl,yes⟩
    unfold emit hole
    congr 1
    funext i j
    cases i <;> simp [leftBit,yes]

theorem lit {u : Program I} {w : Witness J}
    (ne : (emit V a u w : Label I J K) ≠ hole) :
    ∃ i, leftBit V a u w i = true := by
  by_contra h
  apply ne
  unfold emit hole
  congr 1
  funext i j
  have hz : leftBit V a u w i = false := by
    cases b : leftBit V a u w i
    · rfl
    · exact (h ⟨i,b⟩).elim
  simp [hz]

theorem recover {u v : Program I} {w z : Witness J}
    (ne : (emit V a u w : Label I J K) ≠ hole)
    (eqn : (emit V a u w : Label I J K) = emit V a v z) :
    u = v ∧ w = z := by
  have col (i : Option I) : leftBit V a u w i = leftBit V a v z i := by
    have h := congrArg (fun x => x.matrix i none) eqn
    simpa [emit,tailBit] using h
  constructor
  · funext i
    have h := col (some i)
    cases e : a i <;> simpa [leftBit,e] using h
  · obtain ⟨i,hi⟩ := lit V a ne
    have hj := (col i).symm.trans hi
    funext j
    have h := congrArg (fun x => x.matrix i (some j)) eqn
    simpa [emit,hi,hj,tailBit] using h

theorem missing (x : Word I J K fill) :
    image V a x = hole ↔ ∃ w, x = .copy a w ∧ V a w = true := by
  cases x with
  | ordinary y ne => simp [image,ne]
  | spare y r c =>
    have ne : y ≠ hole := fun e => by rw [e] at r; contradiction
    simp [image,ne]
  | copy u w => simp [image,blank_iff]

theorem at_most_one_more (y : Label I J K) (ne : y ≠ hole)
    (x z : Word I J K fill) (hx : image V a x = y) (hz : image V a z = y)
    (nx : x ≠ .ordinary y ne) (nz : z ≠ .ordinary y ne) : x = z := by
  cases x <;> cases z <;> simp only [image] at hx hz
  all_goals try subst_vars; contradiction
  case spare.spare =>
    subst_vars
    rfl
  case copy.copy =>
    obtain ⟨rfl,rfl⟩ := recover V a (by rwa [hx]) (hx.trans hz.symm)
    rfl

variable (j : J)

theorem agreement (x : Word I J K fill) (ne : image V a x ≠ hole) :
    tap j x = guide j (image V a x) := by
  classical
  cases x with
  | ordinary => rfl
  | spare y r c => simp [tap,guide,image,r]
  | copy u w =>
    obtain ⟨i,h⟩ := lit V a (u := u) (w := w) (K := K) ne
    cases e : w j
    · simp [tap,guide,image,emit,tailBit,e]
    · simp [tap,guide,image,emit,tailBit,e]
      exact ⟨i,h⟩

def feasible (fill : Label I J K → Prop) (y : Label I J K) (sign b : Bool) : Prop :=
  ∃ x : Word I J K fill, image V a x = y ∧ (sign ^^ tap j x) = b

theorem exact_missing (sign b : Bool) :
    feasible V a j fill hole sign b ↔
    ∃ w : Witness J, V a w = true ∧ (sign ^^ w j) = b := by
  constructor
  · rintro ⟨x,h,hb⟩
    obtain ⟨w,rfl,ok⟩ := (missing V a x).mp h
    exact ⟨w,ok,hb⟩
  · rintro ⟨w,ok,hb⟩
    exact ⟨.copy a w, (blank_iff V a a w).mpr ⟨rfl,ok⟩,hb⟩

theorem every_other (y : Label I J K) (ne : y ≠ hole) (sign b : Bool) :
    feasible V a j fill y sign b ↔ (sign ^^ guide j y) = b := by
  constructor
  · rintro ⟨x,h,hb⟩
    rw [agreement V a j x (by rwa [h]),h] at hb
    exact hb
  · intro hb
    exact ⟨.ordinary y ne,rfl,hb⟩

def payload (x : Word I J K fill) (j : Option J) : Bool :=
  match x with
  | .ordinary .. => false
  | .spare .. => false
  | .copy _ w => tailBit w j

/-- First wire D is the unprogrammed value masked by any fixed source wire Z.
The second is Z or the fixed alternative Z xor payload. The header of the
question chooses only the pair of names, without knowing the word. -/
theorem active_pair (x : Word I J K fill) (i : Option I) (j : Option J) (Z : Bool) :
    let D := (image V (fun _ => false) x).matrix i j ^^ Z
    let T := Z ^^ payload x j
    let use := match i with | none => false | some l => a l
    (D ^^ (if use then T else Z)) = (image V a x).matrix i j := by
  cases x with
  | ordinary => cases i <;> simp [image,payload]
  | spare => cases i <;> simp [image,payload]
  | copy u w =>
    cases i with
    | none => simp [image,payload,emit,leftBit]
    | some l =>
      cases hu : u l <;> cases ha : a l <;> cases Z <;> cases hj : tailBit w j <;>
        simp [image,payload,emit,leftBit,hu,ha,hj]

/- Count extra labels from a fixed set of candidate ranks, e.g. from one
specified probe bit. Formula evaluation and the size of that set are external.
No filler can be one of the images on the left because of the reserve bit. -/
open scoped Classical in
theorem duplicate_mass (U : Finset (Program I × Witness J)) :
    let f := fun p : Program I × Witness J => (emit V a p.1 p.2 : Label I J K)
    ((U.filter fun p => f p ≠ hole).image f).card +
      (U.filter fun p => p.1 = a ∧ V a p.2 = true).card = U.card := by
  intro f
  have same : (U.filter fun p => p.1 = a ∧ V a p.2 = true) =
      U.filter fun p => f p = hole := by
    ext p
    simp [f,blank_iff]
  rw [same, Finset.card_image_iff.mpr]
  · rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      by_cases he : f p = hole <;> simp [he]
    · rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  · rintro ⟨u,w⟩ h ⟨v,z⟩ _ e
    have ne : (emit V a u w : Label I J K) ≠ hole := (Finset.mem_filter.mp h).2
    obtain ⟨rfl,rfl⟩ := recover V a ne e
    rfl

/-- Every affine solution set containing both missing labels is closed
under toggling its last bit. This is the only linearity hypothesis here.
A set missing the regular graph and containing both missing labels has to
be just the exceptional slice. -/
theorem exceptional_slice (S : Label I J K → Bool → Prop)
    (both : ∀ b, S hole b)
    (toggle : ∀ y b, S y b → S y (!b))
    (empty : ∀ y, y ≠ hole → ¬ S y (guide j y)) (y : Label I J K) (b : Bool) :
    S y b ↔ y = hole := by
  constructor
  · intro h
    by_contra ne
    apply empty y ne
    have ht := toggle y b h
    cases hb : guide j y <;> cases b <;> first | exact h | exact ht
  · rintro rfl
    exact both b

#print axioms exceptional_slice
#print axioms duplicate_mass
#print axioms active_pair
#print axioms blank_iff
#print axioms recover
#print axioms at_most_one_more
#print axioms exact_missing
#print axioms every_other

end PublicMissingSyndrome
