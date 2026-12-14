import Std

namespace PrimeMarginalTransfer

variable {I W : Type}

/-- The elementary symmetric sum through degree t, evaluated on a word. -/
def kernel (f : I → W → Int) (t : Nat) : List I → W → Int
  | [], _ => 1
  | i :: xs, w =>
    match t with
    | 0 => 1
    | k+1 => kernel f (k+1) xs w + f i w * kernel f k xs w

def times : List Int → Int
  | [] => 1
  | x :: xs => x * times xs

theorem observed (f : I → W → Int) (xs : List I) (w : W)
    (t : Nat) (h : xs.length ≤ t) :
    kernel f t xs w = times (xs.map (fun i => 1 + f i w)) := by
  induction xs generalizing t with
  | nil => simp [kernel,times]
  | cons i xs ih =>
    cases t with
    | zero => simp at h
    | succ t =>
      rw [List.length_cons] at h
      rw [kernel, ih (t+1) (by omega), ih t (by omega)]
      simp [Int.add_mul,times]

def mass (ws : List W) (p : W → Int) : Int := (ws.map p).sum

theorem split (ws : List W) (p g : W → Int) :
    mass ws (fun w => p w + g w) = mass ws p + mass ws g := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold mass at *
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

/-- The cancellation premise is applied on the conditional list of
words. Each product involving the additional distinct coordinate has
degree at most t+1, so the orthogonal array calculation makes it zero. -/
theorem removeOutside (f : I → W → Int) (ws : List W)
    (xs ys : List I) (t : Nat)
    (centred : ∀ a i b, xs = a ++ i :: b →
      mass ws (fun w => f i w * kernel f t (b ++ ys) w) = 0) :
    mass ws (kernel f (t+1) (xs ++ ys)) = mass ws (kernel f (t+1) ys) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := centred [] i xs rfl
    rw [List.cons_append]
    change mass ws (fun w => kernel f (t+1) (xs ++ ys) w +
      f i w * kernel f t (xs ++ ys) w) = _
    rw [split, h, Int.add_zero]
    apply ih
    intro a j b ha
    apply centred (i :: a)
    simp [ha]

theorem exactMass (f : I → W → Int) (ws : List W) (xs ys : List I)
    (t : Nat) (v : Int) (len : ys.length ≤ t+1)
    (centred : ∀ a i b, xs = a ++ i :: b →
      mass ws (fun w => f i w * kernel f t (b ++ ys) w) = 0)
    (fixed : ∀ w ∈ ws, times (ys.map (fun i => 1 + f i w)) = v) :
    mass ws (kernel f (t+1) (xs ++ ys)) = (ws.length:Int) * v := by
  rw [removeOutside f ws xs ys t centred]
  clear centred
  induction ws with
  | nil => simp [mass]
  | cons w ws ih =>
    have p := fixed w (by simp)
    have q := ih (by intro x hx; exact fixed x (by simp [hx]))
    unfold mass at *
    rw [List.map_cons, List.sum_cons, observed f ys w (t+1) len, p, q]
    simp [Int.add_mul, Int.add_comm]

/-- On an observed cylinder this product gives the point mass after
dividing through by the size of the whole affine space. -/
theorem pointFactor (q : Int) (flags : List Bool) :
    times (flags.map (fun b => 1 + (if b then q-1 else -1))) =
      if flags.all id then q^flags.length else 0 := by
  induction flags with
  | nil => simp [times]
  | cons b xs ih =>
    cases b with
    | false => simp [times]
    | true =>
      simp only [List.map_cons,times,ih]
      have h : 1 + (q-1) = q := by omega
      cases hv : xs.all id <;> simp [hv,h,Int.pow_succ,Int.mul_comm]

/-- In one group the two adjacent threshold measurements differ only
at one of the fourteen possible counts. -/
theorem isolate (v r : Nat) :
    let f := fun k => (if k ≤ v then 133 else 0) + (v : Int)
    f r - f (r+1) = if r = v then 133 else 0 := by
  dsimp
  split <;> split <;> split <;> omega

end PrimeMarginalTransfer

#print axioms PrimeMarginalTransfer.observed
#print axioms PrimeMarginalTransfer.split
#print axioms PrimeMarginalTransfer.removeOutside
#print axioms PrimeMarginalTransfer.exactMass
#print axioms PrimeMarginalTransfer.pointFactor
#print axioms PrimeMarginalTransfer.isolate
