import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! Prefix parity propagation through a private Boolean chain. -/
namespace PhysicalPnp.ClauseOverlapLadder

abbrev Word (b : ℕ) := Fin b → Bool

/-- XOR of all the bits, in public chain order. -/
def total : {b : ℕ} → Word b → Bool
  | 0, _ => false
  | _+1, a => a 0 ^^ total (Fin.tail a)

def next (x separator rhs : Bool) := (x ^^ separator) ^^ rhs

/-- Scan from the left pinned node to construct every private node value. -/
def path : {b : ℕ} → Bool → Word b → Word b → Word (b+1)
  | 0, start, _, _ => fun _ => start
  | _+1, start, s, a => Fin.cons start (path (next start (s 0) (a 0)) (Fin.tail s) (Fin.tail a))

@[simp] theorem path_first (start : Bool) (s a : Word b) : path start s a 0 = start := by
  cases b <;> rfl

theorem path_step (start : Bool) (s a : Word b) (i : Fin b) :
    path start s a i.succ = next (path start s a i.castSucc) (s i) (a i) := by
  induction b generalizing start with
  | zero => exact i.elim0
  | succ b ih =>
    cases i using Fin.cases with
    | zero => simp [path, path_first]
    | succ j =>
      simpa only [path, ← Fin.succ_castSucc, Fin.cons_succ, Fin.tail_def] using
        ih (next start (s 0) (a 0)) (Fin.tail s) (Fin.tail a) j

theorem path_last (start : Bool) (s a : Word b) :
    path start s a (Fin.last b) = next start (total s) (total a) := by
  induction b generalizing start with
  | zero => cases start <;> rfl
  | succ b ih =>
    change path (next start (s 0) (a 0)) (Fin.tail s) (Fin.tail a) (Fin.last b) = _
    rw [ih]
    have exchange : ∀ u x y z w : Bool,
        next (next u x y) z w = next u (x ^^ z) (y ^^ w) := by decide
    exact exchange ..

/-- For fixed separator values and one endpoint, the edge equations determine all nodes. -/
theorem path_unique (s a : Word b) (u : Word (b+1))
    (steps : ∀ i : Fin b, u i.succ = next (u i.castSucc) (s i) (a i)) :
    u = path (u 0) s a := by
  induction b with
  | zero => funext i; fin_cases i; rfl
  | succ b ih =>
    have tailSteps (i : Fin b) : (Fin.tail u) i.succ =
        next ((Fin.tail u) i.castSucc) ((Fin.tail s) i) ((Fin.tail a) i) := steps i.succ
    have h := ih (Fin.tail s) (Fin.tail a) (Fin.tail u) tailSteps
    have first : (Fin.tail u) 0 = next (u 0) (s 0) (a 0) := steps 0
    rw [first] at h
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun h i

def Chain (s a : Word b) (u : Word (b+1)) : Prop :=
  u 0 = false ∧ u (Fin.last b) = true ∧ ∀ i : Fin b,
    u i.succ = next (u i.castSucc) (s i) (a i)

theorem chain_projection (s a : Word b) : (∃ u, Chain s a u) ↔ total s = !total a := by
  have bit : ∀ v w : Bool, next false v w = true ↔ v = !w := by decide
  constructor
  · rintro ⟨u, lo, hi, steps⟩
    have h := congrFun (path_unique s a u steps) (Fin.last b)
    rw [hi, lo, path_last] at h
    exact (bit ..).mp h.symm
  · intro proj
    exact ⟨path false s a,path_first ..,(path_last ..).trans ((bit ..).mpr proj),path_step false s a⟩

theorem total_false (b : ℕ) : total (fun _ : Fin b => false) = false := by
  induction b with
  | zero => rfl
  | succ b ih => simpa only [total, Bool.false_xor] using ih

/-- A public separator with any prescribed parity when the chain has at least one edge. -/
def marker (b : ℕ) (v : Bool) : Word b := fun i => if i.val=0 then v else false

theorem total_marker (hb : 0 < b) (v : Bool) : total (marker b v) = v := by
  cases b with
  | zero => omega
  | succ b =>
    have tail : Fin.tail (marker (b+1) v) = fun _ => false := by funext i; simp [marker, Fin.tail_def]
    simp [total, marker, tail, total_false]

/-- Alter one independently supplied right-hand side. -/
def toggle (a : Word b) (i : Fin b) : Word b := fun j => if j=i then !a j else a j

theorem total_toggle (a : Word b) (i : Fin b) : total (toggle a i) = !total a := by
  induction b with
  | zero => exact i.elim0
  | succ b ih =>
    have flipL : ∀ v w : Bool, (!v ^^ w) = !(v ^^ w) := by decide
    have flipR : ∀ v w : Bool, (v ^^ !w) = !(v ^^ w) := by decide
    cases i using Fin.cases with
    | zero =>
      have tail : Fin.tail (toggle a 0) = Fin.tail a := by funext j; simp [toggle,Fin.tail_def]
      rw [total, tail, total]
      exact flipL ..
    | succ i =>
      have tail : Fin.tail (toggle a i.succ) = toggle (Fin.tail a) i := by
        funext j; simp [toggle,Fin.tail_def]
      rw [total, tail, ih, total]
      have ne : (0 : Fin (b+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
      simpa only [toggle, if_neg ne] using flipR (a 0) (total (Fin.tail a))

end PhysicalPnp.ClauseOverlapLadder
