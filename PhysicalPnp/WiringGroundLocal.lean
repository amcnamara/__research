import PhysicalPnp.WiringIntegerGround
import PhysicalPnp.WiringCurveBlocks
import Mathlib.InformationTheory.Hamming

/-! Integer moves on the actual straight exact-one ring. The ring has
`r+1` blocks of three consecutive stations. Subtracting adjacent row
equations identifies every lane with its copy in the next block. -/

namespace PhysicalPnp.WiringGroundLocal

open SharingCircle (rot straight word)
open WiringCurve.Blocks (pos addresses)
open private turn0 turn1 turn2 from PhysicalPnp.WiringCurveBlocks

abbrev State (r : ℕ) := Fin (3*r+3)→ℤ
abbrev Feasible (x : State r) := WiringNinePhase.Affine ℤ (rot _) (straight _) x

def place (r : ℕ) (a : Fin (r+1)→Fin 3→ℤ) : State r := fun i=>
  let p := (addresses r).symm i
  a p.1 p.2

@[simp] theorem place_pos (a : Fin (r+1)→Fin 3→ℤ) (j : Fin (r+1)) (l : Fin 3) :
    place r a (pos j l)=a j l := by
  change place r a (addresses r (j,l))=_
  simp [place]

def period (r : ℕ) (a : Fin 3→ℤ) : State r := place r (fun _=>a)

@[simp] theorem period_pos (r : ℕ) (a : Fin 3→ℤ) (j : Fin (r+1)) (l : Fin 3) :
    period r a (pos j l)=a l := place_pos .. 

theorem lane_cases : ∀l : Fin 3,l=0 ∨ l=1 ∨ l=2 := by decide

def residual (x : State r) (i : Fin (3*r+3)) : ℤ := x i+x (rot _ i)+x (straight _ i)-1

def mismatch (x : State r) : ℤ := ∑i,(residual x i)^2

theorem row_zero (x : State r) : (∀i,residual x i=0) ↔ Feasible x := by
  simp only [residual,WiringNinePhase.Affine,Feasible,sub_eq_zero]

theorem windows (x : State r) (j : Fin (r+1)) :
    residual x (pos j 0)=x (pos j 0)+x (pos j 1)+x (pos j 2)-1 ∧
    residual x (pos j 1)=x (pos j 1)+x (pos j 2)+x (pos (rot _ j) 0)-1 ∧
    residual x (pos j 2)=x (pos j 2)+x (pos (rot _ j) 0)+x (pos (rot _ j) 1)-1 := by
  simp [residual,straight,turn0,turn1,turn2]

theorem next (x : State r) (ok : Feasible x) (j : Fin (r+1)) (l : Fin 3) :
    x (pos (rot _ j) l)=x (pos j l) := by
  have rows := windows x j
  have first_ := (windows x (rot _ j)).1
  have zero := (row_zero x).mpr ok
  simp only [zero] at rows first_
  obtain ⟨u,v,w⟩ := rows
  rcases lane_cases l with rfl|rfl|rfl <;> omega

theorem constant_lane (x : State r) (ok : Feasible x) (j : Fin (r+1)) (l : Fin 3) :
    x (pos j l)=x (pos 0 l) := by
  induction j using Fin.induction with
  | zero=>rfl
  | succ i ih=>
    have h := next x ok i.castSucc l
    rw [show rot _ i.castSucc=i.succ from finRotate_of_lt i.isLt] at h
    exact h.trans ih

theorem phase_iff (r : ℕ) (a : Fin 3→ℤ) : Feasible (period r a) ↔ a 0+a 1+a 2=1 := by
  rw [←row_zero]
  constructor
  · intro h
    have eq := (windows (period r a) (0 : Fin (r+1))).1
    simp only [h,period_pos] at eq; omega
  · intro h i
    obtain ⟨⟨j,l⟩,rfl⟩ := (addresses r).surjective i
    obtain ⟨u,v,w⟩ := windows (period r a) j
    simp only [period_pos] at u v w
    change residual _ (pos j l)=_
    rcases lane_cases l with rfl|rfl|rfl <;> omega

theorem criterion (x : State r) :
    Feasible x ↔ ∃a : Fin 3→ℤ, x=period r a ∧ a 0+a 1+a 2=1 := by
  constructor
  · intro h
    let a (l : Fin 3) := x (pos (0 : Fin (r+1)) l)
    have hx : x=period r a := by
      funext i
      obtain ⟨⟨j,l⟩,rfl⟩ := (addresses r).surjective i
      change x (pos j l)=period r a (pos j l)
      rw [period_pos]
      exact constant_lane x h j l
    exact ⟨a,hx,(phase_iff ..).mp (hx ▸ h)⟩
  · rintro ⟨a,rfl,h⟩; exact (phase_iff ..).mpr h

theorem distance_sum [Fintype α] (x y : α→ℤ) :
    hammingDist x y=∑i : α,if x i≠y i then 1 else 0 := Finset.card_filter ..

theorem distance_period (r : ℕ) (a b : Fin 3→ℤ) :
    hammingDist (period r a) (period r b)=(r+1)*hammingDist a b := by
  rw [distance_sum,←(addresses r).sum_comp,Fintype.sum_prod_type,distance_sum a b]
  change (∑j : Fin (r+1),∑l : Fin 3,if period r a (pos j l)≠period r b (pos j l) then 1 else 0)=_
  simp

/-- Every integer solution distinct from another differs on two whole
lanes at least. This applies also to large-amplitude moves. -/
theorem feasible_distance (x y : State r) (hx : Feasible x) (hy : Feasible y) (ne : x≠y) :
    2*(r+1)≤hammingDist x y := by
  obtain ⟨a,rfl,sa⟩ := (criterion x).mp hx
  obtain ⟨b,rfl,sb⟩ := (criterion y).mp hy
  rw [distance_period,Nat.mul_comm 2]
  apply Nat.mul_le_mul_left
  by_contra! low
  apply ne
  apply congrArg (period r)
  rw [distance_sum,Fin.sum_univ_three] at low
  funext i;rcases lane_cases i with rfl|rfl|rfl <;> split_ifs at low <;> omega

def signed (r : ℕ) : State r := period r ![-1,1,1]
def boolean (r : ℕ) : State r := period r ![0,0,1]

theorem signed_feasible (r : ℕ) : Feasible (signed r) := (phase_iff ..).mpr rfl
theorem boolean_feasible (r : ℕ) : Feasible (boolean r) := (phase_iff ..).mpr rfl

theorem sharp_distance (r : ℕ) : hammingDist (signed r) (boolean r)=2*(r+1) := by
  rw [signed,boolean,distance_period,show hammingDist (![-1,1,1] : Fin 3→ℤ) ![0,0,1]=2 by decide]
  exact Nat.mul_comm _ _

theorem raw_yes (r : ℕ) : HistoryCNF.BinarySAT (word (rot (3*r+3)) (straight _)) :=
  (SharingCircle.word_iff ..).mpr ⟨_,WiringCurve.phase_straight _ (by omega) (2 : Fin 3)⟩

end PhysicalPnp.WiringGroundLocal
