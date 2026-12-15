import ExtractTraverse

/-! One program on literal lists. Calculate the number of coins on the
empty table of the given size. Recover the output length from the table's
first row, even when there are no input bits or no gates. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false


namespace Loop.Binary
open Source Schedule Machine

open Circuit

variable {n v m : ℕ} (T : SearchCode)

def emptyTable (n : ℕ) := grid (n := n) (fun _ _ _ => false)

def budget (A : Grid) : ℕ :=
  execute T.length ⟨emptyTable A.length,[],[]⟩

def width (A : Grid) : ℕ :=
  let row := A.getD 0 []
  (row.findIdx? fun column => column.getD 0 false).getD 0

def run (A : Grid) (tape : List Bit) : Option (List Bit) :=
  let v : Frame := ⟨A,tape,[]⟩
  if execute T.live v = 1 then
    some (collect (width A) (fun i =>
      if execute T.digit (v.push i) = 1 then 1 else 0))
  else none

theorem blank (n : ℕ) :
    Frame.semantic ⟨emptyTable n,[],[]⟩ = SearchCode.blank n := by
  unfold SearchCode.blank emptyTable
  apply grid_eq _ _ _ _ (grid_length _) (grid_read _ _)
  simp

theorem budget_eq (h : Unary.smallProgram T) (A : Grid) :
    budget T A = T.coins A.length := by
  rw [budget,execute_eq _ h.1,blank,SearchCode.coins]

theorem width_eq (D : Diagram v m) : width (grid D.encode) = v := by
  let n := spanSize v m
  let z : Fin (spanSize v m) := ⟨0,by unfold spanSize; omega⟩
  let row := (grid D.encode).getD 0 []
  have hr : row = List.ofFn (fun i => collect 2 fun b => D.encode z i b) := by
    have h := z.isLt
    change 0 < spanSize v m at h
    simp only [row,grid,List.getD_eq_getElem?_getD,List.getElem?_ofFn,h,dite_true]
    rfl
  have hh : row.length = n := by simp [hr,n]
  let check := fun x : List Bool => x.getD 0 false
  have entry (i : ℕ) (hi : i < row.length) :
      check row[i] = true ↔ i=v := by
    have hn : i < spanSize v m := by rw [hh] at hi; exact hi
    have get : row[i] = collect 2 (fun b => D.encode z ⟨i,hn⟩ b) := by
      simp only [hr,List.getElem_ofFn]
    rw [get]
    exact parse_length D ⟨i,hn⟩
  have hl : v < row.length := by rw [hh]; unfold n spanSize; omega
  have he : row.findIdx? check = some v := by
    rw [List.findIdx?_eq_some_iff_getElem]
    exact ⟨hl,(entry _ hl).mpr rfl,fun j hj h => hj.ne ((entry _ _).mp h)⟩
  change (row.findIdx? check).getD 0 = _
  rw [he]; rfl

theorem run_eq (h : Unary.smallProgram T) (D : Diagram v m)
    (w : Bits (T.coins (spanSize v m))) :
    run T (grid D.encode) (List.ofFn w) = (solve T D w).map List.ofFn := by
  unfold run solve SearchCode.run SearchCode.read
  dsimp only
  rw [execute_eq _ h.2.1,initial,width_eq]
  split
  · dsimp only [Option.map]
    congr 1
    apply congrArg List.ofFn
    funext i
    dsimp only
    rw [execute_eq _ h.2.2,Frame.growing,initial]
    simp [Diagram.inputs,mark]
  · rfl

#print axioms budget_eq
#print axioms width_eq
#print axioms run_eq

theorem coin_budget (h : Unary.smallProgram T) (D : Diagram v m) :
    budget T (grid D.encode) = T.coins (spanSize v m) := by
  rw [budget_eq T h,grid_length]

def verifies (D : Diagram v m) (l : List Bit) :=
  ∃ x, D.accept x ∧ List.ofFn x = l

theorem no_false (hs : Safe T) (ht : Unary.smallProgram T) (D : Diagram v m)
    (l : List Bit) (hl : l.length = budget T (grid D.encode)) :
    ∀ y, run T (grid D.encode) l = some y → verifies D y := by
  rw [coin_budget T ht] at hl
  obtain ⟨w,rfl⟩ : ∃ w : Bits (T.coins (spanSize v m)), List.ofFn w = l := by
    refine ⟨fun i => l[i.val]'(by rw [hl]; exact i.isLt),?_⟩
    apply List.ext_getElem
    · simp [hl]
    intro i hi hi'
    rw [List.getElem_ofFn]
  rw [run_eq T ht]
  intro y e
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨x,hs _ _ _ _ _ hx,rfl⟩

theorem half (hc : Complete T) (ht : Unary.smallProgram T) (D : Diagram v m)
    (yes : ∃ x, D.accept x) : 1/2 ≤ 𝔼 w : Bits (budget T (grid D.encode)),
      found (run T (grid D.encode) (List.ofFn w)) := by
  have same (z : Option (Bits v)) : found (z.map List.ofFn) = found z := by
    cases z <;> simp [found]
  rw [coin_budget T ht]
  simp_rw [run_eq T ht,same]
  exact hc v m D yes

#print axioms no_false
#print axioms half

end Loop.Binary
end PublicExtraction
