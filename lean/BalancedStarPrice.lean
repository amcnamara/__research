import Std.Tactic

/-! Exact finite Bernoulli counts and a supporting line for the 15-by-15 minimum. -/
namespace BalancedStar

/-- Homogeneous coefficients are ordered by increasing power of the hit weight. -/
def eval (x y : Int) : List Int → Int
  | [] => 0
  | a :: p => a * y^p.length + x * eval x y p

private theorem eval_zero_end (p : List Int) (x y : Int) :
    eval x y (p ++ [0]) = y * eval x y p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [List.cons_append, eval, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add, Int.pow_succ, ih, Int.mul_add]
    ac_rfl

private theorem eval_shift (p : List Int) (x y : Int) :
    eval x y (0::p) = x * eval x y p := by simp [eval]

private theorem eval_add (p q : List Int) (h : p.length=q.length) (x y : Int) :
    eval x y (List.zipWith (· + ·) p q) = eval x y p + eval x y q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [eval]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      have e : p.length=q.length := by simpa using h
      simp only [List.zipWith, eval, List.length_zipWith, e, Nat.min_self,
        ih q e, Int.add_mul, Int.mul_add]
      ac_rfl

private theorem eval_scale (k : Int) (p : List Int) (x y : Int) :
    eval x y (p.map (k * ·)) = k * eval x y p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    simp only [List.map_cons,eval,List.length_map,ih,Int.mul_add]
    ac_rfl

def blend (p q : List Int) : List Int :=
  List.zipWith (· + ·) (p ++ [0]) (0 :: q)

private theorem blend_len (p q : List Int) (h : p.length=q.length) :
    (blend p q).length = p.length+1 := by simp [blend,h]

private theorem eval_blend (p q : List Int) (h : p.length=q.length) (x y : Int) :
    eval x y (blend p q) = y * eval x y p + x * eval x y q := by
  rw [blend,eval_add _ _ (by simp [h]),eval_zero_end,eval_shift]

/-- Adjacent entries are the payoffs when the next trial misses or hits. -/
def adjacent (op : α → α → α) : List α → List α
  | a :: b :: xs => op a b :: adjacent op (b :: xs)
  | _ => []

def levels (op : α → α → α) : Nat → List α → List α
  | 0, xs => xs
  | n+1, xs => levels op n (adjacent op xs)

private theorem adjacent_map (xs : List α) (op : α → α → α) (f : α → β)
    (next : β → β → β)
    (law : ∀ a ∈ xs, ∀ b ∈ xs, f (op a b) = next (f a) (f b)) :
    (adjacent op xs).map f = adjacent next (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [adjacent, List.map_cons]
      rw [law a (by simp) b (by simp),ih (by
        intro u hu v hv
        exact law u (by simp [hu]) v (by simp [hv]))]
      rfl

private theorem adjacent_property (xs : List α) (op : α → α → α) (P : α → Prop)
    (law : ∀ a ∈ xs, ∀ b ∈ xs, P (op a b)) : ∀ z ∈ adjacent op xs, P z := by
  induction xs with
  | nil => simp [adjacent]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacent]
    | cons b xs =>
      intro z hz
      rcases List.mem_cons.mp hz with eq|mem
      · exact eq ▸ law a (by simp) b (by simp)
      · exact ih (by
          intro u hu v hv
          exact law u (by simp [hu]) v (by simp [hv])) z mem

def weighted (x y a b : Int) := y*a+x*b

private theorem levels_eval (n d : Nat) (xs : List (List Int))
    (len : ∀ u ∈ xs, u.length=d) (x y : Int) :
    (levels blend n xs).map (eval x y) =
      levels (weighted x y) n (xs.map (eval x y)) := by
  induction n generalizing xs d with
  | zero => rfl
  | succ n ih =>
    have len' : ∀ z ∈ adjacent blend xs, z.length=d+1 := by
      apply adjacent_property
      intro a ha b hb
      rw [blend_len a b ((len a ha).trans (len b hb).symm),len a ha]
    rw [levels, ih (d+1) _ len', adjacent_map xs blend (eval x y) (weighted x y)
      (by intro a ha b hb; exact eval_blend a b ((len a ha).trans (len b hb).symm) x y)]
    rfl

def constantRow (i : Nat) : List (List Int) :=
  (List.range 16).map (fun j => [Int.ofNat (min i j)])

def sideCoeffs (i : Nat) : List Int := (levels blend 15 (constantRow i)).headD []
def coefficients : List Int :=
  (levels blend 15 ((List.range 16).map sideCoeffs)).headD []

/-- Exact unnormalized minimum for independent binomials with the two named hit/miss pairs. -/
def price (x y u v : Int) : Int :=
  let side := fun i : Nat =>
    (levels (weighted u v) 15 ((List.range 16).map (fun j => Int.ofNat (min i j)))).headD 0
  (levels (weighted x y) 15 ((List.range 16).map side)).headD 0

private theorem head_eval (xs : List (List Int)) (x y : Int) :
    eval x y (xs.headD []) = (xs.map (eval x y)).headD 0 := by
  cases xs <;> rfl

private theorem side_eval (i : Nat) (x y : Int) :
    eval x y (sideCoeffs i) =
      (levels (weighted x y) 15 ((List.range 16).map (fun j => Int.ofNat (min i j)))).headD 0 := by
  rw [sideCoeffs,head_eval,levels_eval 15 1 _ (by
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    rfl)]
  simp [constantRow,List.map_map,Function.comp_def,eval]

theorem price_diagonal (x y : Int) : eval x y coefficients = price x y x y := by
  have all : ∀ i : Fin 16, (sideCoeffs i.val).length=16 := by decide
  have len : ∀ u ∈ (List.range 16).map sideCoeffs, u.length=16 := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    exact all ⟨i,List.mem_range.mp hi⟩
  rw [coefficients, head_eval, levels_eval 15 16 _ len]
  simp [price,List.map_map,Function.comp_def,side_eval]

private def timesLinear (sx sy : Int) (p : List Int) :=
  blend (p.map (sy * ·)) (p.map (sx * ·))

private theorem eval_linear (sx sy : Int) (p : List Int) (x y : Int) :
    eval x y (timesLinear sx sy p) = (sx*x+sy*y) * eval x y p := by
  rw [timesLinear,eval_blend _ _ (by simp),eval_scale,eval_scale,Int.add_mul]
  ac_rfl

private def totalPoly : Nat → List Int
  | 0 => [1]
  | n+1 => let p := totalPoly n; blend p p

private theorem total_eval (n : Nat) (x y : Int) :
    eval x y (totalPoly n) = (x+y)^n := by
  induction n with
  | zero => simp [totalPoly,eval]
  | succ n ih =>
    rw [totalPoly,eval_blend _ _ rfl,ih,Int.pow_succ,Int.mul_add]
    ac_rfl

def denom : Int := 288230376151711744
def slopeNum : Int := 131601328998721864
def interceptCost : Int := 5834344442811821

private def residual : List Int :=
  let costs := List.zipWith (· + ·) (coefficients.map (denom * ·))
    ((totalPoly 30).map ((30*interceptCost) * ·))
  List.zipWith (· + ·) costs ((0::totalPoly 29).map ((-(30*slopeNum)) * ·))

/-- Coefficient division by y² − 6xy + 9x², starting at the pure y term. -/
private def division (older previous : Int) : List Int → List Int
  | [] => []
  | a :: tail =>
    let next := a + 6*previous - 9*older
    next :: division previous next tail

private def quotientCoeffs := (division 0 0 residual).take 29

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem factor_coefficients :
    residual = timesLinear (-3) 1 (timesLinear (-3) 1 quotientCoeffs) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem positive_coefficients :
    quotientCoeffs.length=29 ∧ quotientCoeffs.all (fun a => decide (0<a))=true := by decide

private theorem eval_nonnegative (p : List Int) (x y : Int) (hx : 0≤x) (hy : 0≤y)
    (hn : ∀ a ∈ p, 0≤a) : 0≤eval x y p := by
  induction p with
  | nil => exact Int.le_refl 0
  | cons a p ih =>
    exact Int.add_nonneg (Int.mul_nonneg (hn a (by simp)) (Int.pow_nonneg hy))
      (Int.mul_nonneg hx (ih (fun z hz => hn z (by simp [hz]))))

set_option maxRecDepth 16384 in
private theorem residual_eval (x y : Int) :
    eval x y residual = denom * price x y x y + 30*interceptCost*(x+y)^30 -
      30*slopeNum*(x*(x+y)^29) := by
  rw [residual,eval_add _ _ (by decide),eval_add _ _ (by decide),eval_scale,eval_scale,
    eval_scale,price_diagonal,total_eval,eval_shift,total_eval,Int.neg_mul,Int.sub_eq_add_neg]

/-- A tangent at one quarter, valid for every pair of nonnegative integer weights. -/
theorem diagonal_support (x y : Int) (hx : 0≤x) (hy : 0≤y) :
    30*slopeNum*(x*(x+y)^29) ≤ denom * price x y x y + 30*interceptCost*(x+y)^30 := by
  have h := congrArg (eval x y) factor_coefficients
  rw [residual_eval,eval_linear,eval_linear] at h
  have hq := eval_nonnegative quotientCoeffs x y hx hy (by
    intro a ha
    have pos := (List.all_eq_true.mp positive_coefficients.2) a ha
    have : 0<a := of_decide_eq_true pos
    omega)
  let t : Int := -3*x+1*y
  have sq : 0≤t*t := by
    by_cases ht : 0≤t
    · exact Int.mul_nonneg ht ht
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hprod := Int.mul_nonneg sq hq
  change 0≤(-3*x+1*y)*(-3*x+1*y)*eval x y quotientCoeffs at hprod
  rw [Int.mul_assoc] at hprod
  omega

end BalancedStar
