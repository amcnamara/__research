import BalancedStarPrice

/-! Unequal sign-bank rates and positive mixtures for the fifteen-by-fifteen price. -/
namespace BalancedStar

private def tab : Nat → Nat → (Nat → α) → List α
  | 0, _, _ => []
  | n+1, i, f => f i :: tab n (i+1) f

private theorem adjacent_tab (op : α → α → α) (n i : Nat) (f : Nat → α) :
    adjacent op (tab (n+1) i f) = tab n i (fun k => op (f k) (f (k+1))) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change _ :: adjacent op (tab (n+1) (i+1) f) = _ :: _
    rw [ih]

private def run (op : α → α → α) : Nat → (Nat → α) → Nat → α
  | 0, f, i => f i
  | n+1, f, i => run op n (fun k => op (f k) (f (k+1))) i

private theorem levels_tab (op : α → α → α) (n i : Nat) (f : Nat → α) :
    levels op n (tab (n+1) i f) = [run op n f i] := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [levels,adjacent_tab,ih]
    rfl

private theorem read_side (x y : Int) (f : Nat → Int) :
    (levels (weighted x y) 15 ((List.range 16).map f)).headD 0 =
      run (weighted x y) 15 f 0 := by
  change (levels (weighted x y) 15 (tab (15+1) 0 f)).headD 0 = _
  rw [levels_tab]
  rfl

private theorem raw_price (x y u v : Int) :
    price x y u v = run (weighted x y) 15
      (fun i => run (weighted u v) 15 (fun j => Int.ofNat (min i j)) 0) 0 := by
  simp only [price,read_side]

private theorem weighted_le (x y a b e f : Int) (hx : 0≤x) (hy : 0≤y)
    (ha : a≤e) (hb : b≤f) : weighted x y a b ≤ weighted x y e f :=
  Int.add_le_add (Int.mul_le_mul_of_nonneg_left ha hy) (Int.mul_le_mul_of_nonneg_left hb hx)

private theorem terminal_le (x y : Int) (hx : 0≤x) (hy : 0≤y) (n : Nat)
    (f g : Nat → Int) (point : ∀ i, f i≤g i) (i : Nat) :
    run (weighted x y) n f i ≤ run (weighted x y) n g i := by
  induction n generalizing f g with
  | zero => exact point i
  | succ n ih =>
    exact ih _ _ (fun j => weighted_le _ _ _ _ _ _ hx hy (point j) (point (j+1)))

private theorem raised_trial (x y s a b : Int) (hs : 0≤s) (h : a≤b) :
    weighted x y a b ≤ weighted (x+s) (y-s) a b := by
  have h' := Int.mul_le_mul_of_nonneg_left h hs
  simp only [weighted,Int.add_mul,Int.sub_mul]
  omega

private theorem coupled (x y s : Int) (hx : 0≤x) (hs : 0≤s) (hsy : s≤y) (n : Nat)
    (f g : Nat → Int) (point : ∀ i, f i≤g i) (inc : ∀ i, g i≤g (i+1)) (i : Nat) :
    run (weighted x y) n f i ≤ run (weighted (x+s) (y-s)) n g i := by
  induction n generalizing f g with
  | zero => exact point i
  | succ n ih =>
    apply ih
    · intro j
      exact Int.le_trans (weighted_le _ _ _ _ _ _ hx (by omega) (point j) (point (j+1)))
        (raised_trial x y s _ _ hs (inc j))
    · intro j
      exact weighted_le _ _ _ _ _ _ (by omega) (by omega) (inc j) (inc (j+1))

/-- Either sign may have the smaller probability. Each increase preserves total mass. -/
theorem heterogeneous_price (x y s t : Int) (hx : 0≤x)
    (hs : 0≤s) (hsy : s≤y) (ht : 0≤t) (hty : t≤y) :
    price x y x y ≤ price (x+s) (y-s) (x+t) (y-t) := by
  rw [raw_price,raw_price]
  apply coupled x y s hx hs hsy
  · intro i
    apply coupled x y t hx ht hty
    · intro j; exact Int.le_refl _
    · intro j
      exact Int.ofNat_le.mpr (Nat.le_min.mpr
        ⟨Nat.min_le_left i j,Nat.le.step (Nat.min_le_right i j)⟩)
  · intro i
    apply terminal_le _ _ (by omega) (by omega)
    intro j
    exact Int.ofNat_le.mpr (Nat.le_min.mpr
      ⟨Nat.le.step (Nat.min_le_left i j),Nat.min_le_right i j⟩)

/-- The supporting line applies to the true minimum even at unequal sign-bank rates. -/
theorem bank_support (x y s t : Int) (hx : 0≤x)
    (hs : 0≤s) (hsy : s≤y) (ht : 0≤t) (hty : t≤y) :
    30*slopeNum*(x*(x+y)^29) ≤
      denom * price (x+s) (y-s) (x+t) (y-t) + 30*interceptCost*(x+y)^30 := by
  exact Int.le_trans (diagonal_support x y hx (by omega))
    (Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left
      (heterogeneous_price x y s t hx hs hsy ht hty) (by decide : 0≤denom)) _)

structure Bank where
  weight : Nat
  common : Nat
  positiveExtra : Nat
  negativeExtra : Nat

def Fits (m : Int) (b : Bank) : Prop :=
  (b.common:Int) + (b.positiveExtra:Int) ≤ m ∧
  (b.common:Int) + (b.negativeExtra:Int) ≤ m

def bankPrice (m : Int) (b : Bank) : Int :=
  let x : Int := b.common
  let s : Int := b.positiveExtra
  let t : Int := b.negativeExtra
  price (x+s) (m-x-s) (x+t) (m-x-t)

def weightedSum (f : Bank → Int) : List Bank → Int
  | [] => 0
  | b :: bs => (b.weight:Int)*f b + weightedSum f bs

def weightSum := weightedSum (fun _ => 1)
def hitSum := weightedSum (fun b => (b.common:Int))

private theorem one_bank (m : Int) (b : Bank) (fit : Fits m b) :
    (30*slopeNum*m^29)*(b.common:Int) ≤ denom*bankPrice m b + 30*interceptCost*m^30 := by
  obtain ⟨hp,hn⟩ := fit
  have lower := bank_support (b.common:Int) (m-b.common) b.positiveExtra b.negativeExtra
    (Int.ofNat_nonneg _) (Int.ofNat_nonneg _) (by omega)
    (Int.ofNat_nonneg _) (by omega)
  rw [show (b.common:Int)+(m-b.common)=m by omega] at lower
  exact le_of_eq_of_le (by ac_rfl) lower

private theorem merge_costs (k d f z q u : Int) :
    k*(d*f+z)+(d*q+z*u)=d*(k*f+q)+z*(k+u) := by
  simp only [Int.mul_add]
  ac_rfl

theorem mixture_support (m : Int) (bs : List Bank) (fits : ∀ b ∈ bs, Fits m b) :
    (30*slopeNum*m^29)*hitSum bs ≤
      denom*weightedSum (bankPrice m) bs + (30*interceptCost*m^30)*weightSum bs := by
  induction bs with
  | nil => simp [hitSum,weightSum,weightedSum]
  | cons b bs ih =>
    have first := Int.mul_le_mul_of_nonneg_left (one_bank m b (fits b (by simp)))
      (Int.ofNat_nonneg b.weight)
    have rest := ih (fun u hu => fits u (by simp [hu]))
    calc
      _ = (b.weight:Int)*((30*slopeNum*m^29)*(b.common:Int)) +
          (30*slopeNum*m^29)*hitSum bs := by
        simp only [hitSum,weightedSum,Int.mul_add]
        ac_rfl
      _ ≤ (b.weight:Int)*(denom*bankPrice m b+30*interceptCost*m^30) +
          (denom*weightedSum (bankPrice m) bs+(30*interceptCost*m^30)*weightSum bs) :=
        Int.add_le_add first rest
      _ = _ := by
        simp only [weightedSum,weightSum,Int.mul_one]
        exact merge_costs _ _ _ _ _ _

/-- The loss before index collisions and integer repetition, at eta = 2^(-25). -/
theorem before_distinct_indices (m : Int) (hm : 0≤m) (bs : List Bank)
    (fits : ∀ b ∈ bs, Fits m b)
    (old : (33554432-288)*weightSum bs*m ≤ 134217728*hitSum bs) :
    14190224563792424587663 * (30*(m^30*weightSum bs)) ≤
      151115727451828646838272 * weightedSum (bankPrice m) bs := by
  have h1 : (33554432-288)*(m^30*weightSum bs) ≤ 134217728*(m^29*hitSum bs) := by
    calc
      _ = m^29*((33554432-288)*weightSum bs*m) := by rw [Int.pow_succ m 29]; ac_rfl
      _ ≤ m^29*(134217728*hitSum bs) :=
        Int.mul_le_mul_of_nonneg_left old (Int.pow_nonneg hm)
      _ = _ := by ac_rfl
  have h2 : (30*slopeNum)*(m^29*hitSum bs) ≤ denom*weightedSum (bankPrice m) bs +
      (30*interceptCost)*(m^30*weightSum bs) := by
    simpa only [Int.mul_assoc] using mixture_support m bs fits
  simp only [slopeNum,denom,interceptCost] at h2
  omega

/-- The displayed integer budget is the directed injection cost and the multiplicity ratio. -/
theorem strict_printed_margin (q total rows failed : Int)
    (ht : 0<total) (hr : 0<rows)
    (priceLower : 14190224563792424587663*total ≤ 151115727451828646838272*q)
    (sampling : (4*96389*33554432)*(rows*q) ≤
      (4*96389*33554433)*(failed*total) + (59*33554432)*(rows*total)) :
    3*rows < 32*failed := by
  have lower : 14190224563792424587663*(rows*total) ≤ 151115727451828646838272*(rows*q) := by
    calc
      _ = rows*(14190224563792424587663*total) := by ac_rfl
      _ ≤ rows*(151115727451828646838272*q) :=
        Int.mul_le_mul_of_nonneg_left priceLower (by omega)
      _ = _ := by ac_rfl
  by_cases h : 3*rows<32*failed
  · exact h
  · have upper : 32*(failed*total) ≤ 3*(rows*total) := by
      calc
        _ = total*(32*failed) := by ac_rfl
        _ ≤ total*(3*rows) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        _ = _ := by ac_rfl
    have positive := Int.mul_pos hr ht
    omega

/-- Minimum bank size certified by this particular error budget. -/
theorem size_cutoff (k : Int) :
    3*(4*(k-1)*33554433)*151115727451828646838272 +
        32*(59*33554432)*151115727451828646838272 <
      32*(4*(k-1)*33554432)*14190224563792424587663 ↔ 96390≤k := by
  omega

/-- The two external hypotheses concern coherent old words and the finite sampling printer. -/
theorem printed_degree_thirty (m rows failed : Int) (bs : List Bank) (hm : 0≤m)
    (fits : ∀ b ∈ bs, Fits m b) (hr : 0<rows) (ht : 0<30*(m^30*weightSum bs))
    (old : (33554432-288)*weightSum bs*m ≤ 134217728*hitSum bs)
    (sampling : (4*96389*33554432)*(rows*weightedSum (bankPrice m) bs) ≤
      (4*96389*33554433)*(failed*(30*(m^30*weightSum bs))) +
      (59*33554432)*(rows*(30*(m^30*weightSum bs)))) :
    3*rows<32*failed :=
  strict_printed_margin _ _ _ _ ht hr (before_distinct_indices m hm bs fits old) sampling

/-- Larger banks obey the same conclusion with their own directed cost. -/
theorem printed_at_larger_bank (k m rows failed : Int) (bs : List Bank) (hk : 96390≤k)
    (hm : 0≤m) (fits : ∀ b ∈ bs, Fits m b) (hr : 0<rows)
    (ht : 0<30*(m^30*weightSum bs))
    (old : (33554432-288)*weightSum bs*m ≤ 134217728*hitSum bs)
    (sampling : (4*(k-1))*(33554432*(rows*weightedSum (bankPrice m) bs) -
        33554433*(failed*(30*(m^30*weightSum bs)))) ≤
      (59*33554432)*(rows*(30*(m^30*weightSum bs)))) :
    3*rows<32*failed := by
  let z := 33554432*(rows*weightedSum (bankPrice m) bs) - 33554433*(failed*(30*(m^30*weightSum bs)))
  let total := 30*(m^30*weightSum bs)
  have fixed : (4*96389)*z ≤ (59*33554432)*(rows*total) := by
    by_cases sign : 0≤z
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : 4*96389≤4*(k-1)) sign) sampling
    · have nonneg := Int.mul_pos hr ht
      exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by decide) (by omega))
        (by change 0≤(59*33554432)*(rows*(30*(m^30*weightSum bs))); omega)
  apply printed_degree_thirty m rows failed bs hm fits hr ht old
  dsimp only [z,total] at fixed
  omega

/-- At the preceding size an actual single-binomial law meets the old scalar threshold.
    The two scalar inequalities then permit exactly three failures in 32 printed rows. -/
def boundaryBank : Bank := ⟨1,33554144,0,0⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem preceding_budget_permits_cutoff :
    let m : Int := 134217728
    let bs := [boundaryBank]
    let total := 30*(m^30*weightSum bs)
    Fits m boundaryBank ∧
    (33554432-288)*weightSum bs*m = 134217728*hitSum bs ∧
    (4*96388*33554432)*(32*weightedSum (bankPrice m) bs) ≤
      (4*96388*33554433)*(3*total) + (59*33554432)*(32*total) := by
  dsimp only [Fits]
  decide

end BalancedStar
