import ExtractBinary

/-! Sequential linked lists. A seek visits a cell for each predecessor
and one at the destination or end marker. The reader's current addresses
are those of the actual trajectory, including all steps after a halt. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false


namespace Loop.Binary
open Source Schedule Machine

open Serial

theorem quadratic (u : ℕ) : 256*(u+2)^2 ≤ sweep u :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

def lap (u : ℕ) := 32*(u+2)

theorem lap_le (u : ℕ) : lap u ≤ sweep u := by
  unfold lap
  exact le_trans (by nlinarith) (quadratic u)

def seek {A : Type} : List A → ℕ → ℕ
  | [],_ => 1
  | _::_,0 => 1
  | _::xs,i+1 => seek xs i + 1

theorem seek_le {A : Type} (l : List A) (i : ℕ) : seek l i ≤ i+1 := by
  induction l generalizing i with
  | nil => simp [seek]
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => rw [seek]; exact Nat.succ_le_succ (ih _)

def boxes (p : Box) (d : Fin 15) (i j k : ℕ) : ℕ :=
  let z := p.getD d.val []
  let x := z.getD i []
  let y := x.getD j []
  seek p d.val + seek z i + seek x j + seek y k

theorem box_bound (p : Box) (d : Fin 15) (i j k : ℕ) :
    boxes p d i j k ≤ i+j+k+18 := by
  unfold boxes
  dsimp only
  exact le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (seek_le _ _) (seek_le _ _)) (seek_le _ _)) (seek_le _ _)) (by omega)

/-- A direction change on a unary counter, a transition-table entry,
stack commands and end tests are charged even for an idle step. A read
is charged once going to the cell and once returning. -/
def action (C : Code) (p : Box) (x : Config C.n) : ℕ :=
  32 + C.n + 2 * boxes p (C.port x.state) x.i x.j x.k

def trace (C : Code) (p : Box) (s : Stream) (n : ℕ) :=
  action C p ((collect n s).foldl (C.advance (fetch p)) C.start)

theorem trace_bound (C : Code) (p : Box) (s : Stream) (n : ℕ) :
    trace C p s n ≤ 68 + C.n + 6*n := by
  unfold trace action
  rw [playback]
  obtain ⟨_,_,hi,hj,hk⟩ := C.storage (fetch p) s n
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (box_bound _ _ _ _ _)) _)
    (by omega)

/-- Sequential calls on exactly t coins. The one-time allowance covers
initializing the box delimiters, the counters and the final fallback. -/
def callFee (C : Code) (a t : ℕ) (p : Box) (s : Stream) (f : ℕ) : ℕ :=
  (32 * (15*a^3+t+C.n+32+f)) + subtotal (trace C p s) t

def volume (C : Code) (a t : ℕ) := 15*a^3 + t + C.n + 32

theorem call_bound (C : Code) (a t : ℕ) (p : Box) (s : Stream) (f : ℕ) :
    callFee C a t p s f ≤ sweep (max (volume C a t) f) := by
  unfold callFee
  rw [subtotal_eq]
  have h : (∑ i : Fin t, trace C p s i.val) ≤ ∑ _ : Fin t, (68+C.n+6*t) :=
    sum_le_sum fun i _ => (trace_bound C p s i.val).trans (by omega)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] at h
  let z := max (volume C a t) f
  have h₁ : 15*a^3+t+C.n+32 ≤ z := le_max_left _ _
  have h₂ : f ≤ z := le_max_right _ _
  have h₃ := h.trans (Nat.mul_le_mul (by omega : t ≤ z) (by omega : 68+C.n+6*t ≤ 68+7*z))
  apply le_trans _ (quadratic z)
  nlinarith

#print axioms call_bound

def arithmeticFee (o : Op) (k b : ℕ) : ℕ :=
  match o with
  | .limited => (cappedScan b k).2
  | _ => lap (max k b)

theorem arithmetic_bound (o : Op) (k b : ℕ) : arithmeticFee o k b ≤ sweep (max k b) := by
  cases o <;> first | exact lap_le _ | exact capped_fee (le_max_right _ _) (le_max_left _ _)

def coinFee (tape : List Bit) (i : ℕ) := 4 + 2*seek tape i

theorem coin_bound (s : List Bit) (i : ℕ) : coinFee s i ≤ sweep i := by
  apply le_trans _ (lap_le i)
  unfold coinFee lap
  have := seek_le s i
  omega

def inputFee (A : Grid) (i j b : ℕ) :=
  let row := A.getD i []
  let col := row.getD j []
  8 + 4*A.length + 2*(i+j+b + seek A i + seek row j + seek col (b%2))

theorem input_bound (A : Grid) (i j b : ℕ) :
    inputFee A i j b ≤ sweep (max A.length (max i (max j b))) := by
  apply le_trans _ (lap_le _)
  unfold inputFee lap
  have := seek_le A i
  have hj := seek_le (A.getD i []) j
  have hb := seek_le ((A.getD i []).getD j []) (b%2)
  dsimp only
  omega

#print axioms input_bound

end Loop.Binary
end PublicExtraction
