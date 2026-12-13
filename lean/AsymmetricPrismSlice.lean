import CubicPrismActivation

/-!
Dropping only the swap of the two leading indices can make the active
row vanish. All block identities are still imposed in all three directions.
-/
namespace CubicPrismActivation.Asymmetry

abbrev L := Fin 7
abbrev B := Fin 4

private def scanAll {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∀ i, p i) :=
  decidable_of_iff ((List.finRange n).all (fun i => decide (p i)) = true) (by
    constructor
    · intro h i
      have mem : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩
      exact of_decide_eq_true (List.all_eq_true.mp h i mem)
    · intro h
      exact List.all_eq_true.mpr (fun i _ => decide_eq_true (h i)))

attribute [local instance] scanAll

def labels (b : B) : List L :=
  match b.val with
  | 0 => [0,1]
  | 1 => [2,3]
  | 2 => [4,5]
  | _ => [6]

def bad (x y : L) : Bool :=
  (x.val / 2 == y.val / 2 && x != y) ||
    (x == 0 && y == 6) || (x == 6 && y == 0)

def system : Blocks L B where
  labels := labels
  conflict := fun x y => bad x y = true
  distinct := by decide
  covers := by
    have mem : ∀ i : L, i ∈ labels ⟨i.val / 2, by omega⟩ := by decide
    exact fun i => ⟨_,mem i⟩
  exclusive := by decide

def choice (u i : L) : Bool := i == 1 || i == u || i == 4 || i == 6

theorem noZero : Absent system 0 := by
  intro s sel hz
  obtain ⟨x,hx,on⟩ := sel.1 3
  change x ∈ ([6] : List L) at hx
  have eq : x = 6 := List.mem_singleton.mp hx
  subst x
  exact sel.2 0 6 hz on (show bad 0 6 = true from rfl)

theorem twoSelectors (u : L) (hu : u = 2 ∨ u = 3) :
    Selection system (fun i => choice u i = true) := by
  have valid : ∀ u : L, u = 2 ∨ u = 3 →
      (∀ b, (labels b).any (choice u) = true) ∧
      (∀ i j, choice u i = true → choice u j = true → bad i j ≠ true) := by decide
  obtain ⟨live,pair⟩ := valid u hu
  exact ⟨fun b => List.any_eq_true.mp (live b),pair⟩

def third (u i j k : L) : Bool := choice u i && choice u j && choice u k

def stray (i j k : L) : Bool :=
  (i == 0 || i == 1) &&
    (((j == 2 || j == 3) && (k == 4 || k == 5)) ||
     ((k == 2 || k == 3) && (j == 4 || j == 5)))

def tensor (i j k : L) : Bool := xor (xor (third 2 i j k) (third 3 i j k)) (stray i j k)

def coordinate (i : L) : Bool := i == 2

set_option maxHeartbeats 2000000

theorem allZeros :
    ∀ i j k, bad i j || bad j k || bad i k → tensor i j k = false := by decide

theorem lastPair : ∀ i j k, tensor i j k = tensor i k j := by decide

theorem compareThird : ∀ i j b,
    parity (labels b) (tensor i j) = parity (labels 0) (tensor i j) := by decide

theorem compareFirst : ∀ j k b, parity (labels b) (fun i => tensor i j k) =
    parity (labels 0) (fun i => tensor i j k) := by decide

theorem originalSlices (i : L) : Legal system (tensor i) := by
  constructor
  · exact lastPair i
  · intro j k h
    change bad j k = true at h
    exact allZeros i j k (by simp [h])
  · intro j u v
    exact (compareThird i j u).trans (compareThird i j v).symm

theorem compareSecond (i k : L) (b c : B) :
    parity (labels b) (fun j => tensor i j k) = parity (labels c) (fun j => tensor i j k) := by
  have h : (fun j => tensor i j k) = tensor i k := funext fun j => lastPair i j k
  rw [h]
  exact (originalSlices i).balance k b c

theorem zeroTotals : ∀ b, parity (labels b) (fun i => tensor i i i) = false := by decide

theorem missingSwap : tensor 0 2 4 ≠ tensor 2 0 4 := by decide

def allLabels : List L := List.finRange 7

theorem originalActive : Active (tensor 0) 4 := ⟨2,rfl⟩

theorem liveAtZero : row allLabels coordinate (tensor 0) 4 = true := by decide

theorem actual : ∀ i j,
    contract allLabels coordinate tensor i j = (choice 2 i && choice 2 j) := by decide

theorem lost : (∀ k, contract allLabels coordinate tensor 0 k = false) ∧
    Active (contract allLabels coordinate tensor) 1 ∧
    ¬ TwoColumns (contract allLabels coordinate tensor) := by
  refine ⟨fun k => (actual 0 k).trans ?_, ⟨1,(actual 1 1).trans rfl⟩, ?_⟩
  · change (false && choice 2 k) = false
    rfl
  · rintro ⟨x,y,⟨i,ix⟩,⟨j,jy⟩,r,diff⟩
    rw [actual] at ix jy
    rw [actual, actual, (Bool.and_eq_true _ _).mp ix |>.2, (Bool.and_eq_true _ _).mp jy |>.2] at diff
    simp at diff

#print axioms noZero
#print axioms twoSelectors
#print axioms allZeros
#print axioms compareFirst
#print axioms compareSecond
#print axioms originalSlices
#print axioms zeroTotals
#print axioms missingSwap
#print axioms originalActive
#print axioms liveAtZero
#print axioms actual
#print axioms lost
end CubicPrismActivation.Asymmetry
