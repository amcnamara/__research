import PhysicalPnp.Machine
import PhysicalPnp.TourSwitchParse
import Mathlib.Logic.Equiv.Fin.Basic

/-! Raw row-major adjacency bits carry no dimension field. Find the square
side by an explicit bounded scan. Non-square strings and the empty graph
are rejected by the ordinary shape and degree checks. -/
namespace PhysicalPnp.TourSwitchWord

open TourSwitchParse (Matrix Regular parse matrix)

def square (len : ℕ) := (List.range (len+1)).find? (fun k => k*k == len)
def side (len : ℕ) := (square len).getD 0

theorem square_iff (len n : ℕ) : square len = some n ↔ n*n = len := by
  constructor
  · intro found
    exact beq_iff_eq.mp (List.find?_some (p := fun k : ℕ => k*k == len) found)
  · rintro rfl
    have inside : n ∈ List.range (n*n+1) := List.mem_range.mpr (by nlinarith [Nat.le_mul_self n])
    cases eq : square (n*n) with
    | none => exact False.elim ((List.find?_eq_none.mp eq) n inside (by simp))
    | some k =>
      have h : k*k=n*n := beq_iff_eq.mp (List.find?_some (p := fun k : ℕ => k*k == n*n) eq)
      congr 1; nlinarith

@[simp] theorem side_square (n : ℕ) : side (n*n) = n := by simp [side,(square_iff _ _).2 rfl]

theorem side_le (len : ℕ) : side len ≤ len := by
  unfold side
  cases eq : square len with
  | none => exact Nat.zero_le _
  | some n => exact (Nat.le_mul_self n).trans ((square_iff _ _).1 eq).le

def decode (bits : Word) := parse (side bits.length) bits

theorem decode_iff (bits : Word) : (decode bits).isSome = true ↔
    ∃ n, bits.length = n*n ∧ Regular (matrix n bits) := by
  rw [decode,TourSwitchParse.parse_isSome]
  constructor
  · rintro ⟨len, valid⟩; exact ⟨_,len,valid⟩
  · rintro ⟨n,len,valid⟩
    have shape : side bits.length = n := len ▸ side_square n
    rw [shape]
    exact ⟨len,valid⟩

def encode (A : Matrix n) : Word :=
  List.ofFn (fun k : Fin (n*n) => let ij := finProdFinEquiv.symm k; A ij.1 ij.2)

@[simp] theorem encode_length (A : Matrix n) : (encode A).length = n*n := List.length_ofFn

@[simp] theorem matrix_encode (A : Matrix n) : matrix n (encode A) = A := by
  funext i j
  let k : Fin (n*n) := finProdFinEquiv (i,j)
  have address : k.val = i.val*n+j.val := by change j.val+n*i.val=_; ac_rfl
  have entry : (encode A)[k.val]? = some (A i j) := by
    simp only [encode,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte]
    change some (A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = _
    rw [Equiv.symm_apply_apply]
  simpa [matrix,TourSwitchParse.bytes,←address] using congrArg (fun a : Option Bool => a.getD false) entry

end PhysicalPnp.TourSwitchWord
