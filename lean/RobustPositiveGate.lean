import RobustGate

/-! Sum the six literal high-bit shifts of each numbered gate, or pair two such sums term by term. -/
namespace RobustLift.Positive
open RobustLift

structure Four where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
deriving DecidableEq

def countFour (p : Four) := p.a.toNat+p.b.toNat+p.c.toNat+p.d.toNat
def oddFour (p : Four) := p.a ^^ p.b ^^ p.c ^^ p.d
def xorFour (p q : Four) : Four := ⟨p.a ^^ q.a,p.b ^^ q.b,p.c ^^ q.c,p.d ^^ q.d⟩
def highBits (h : Nat) (i : Fin 6) := h.testBit i.val
def orientation (h : Fin 6 → Bool) : Four :=
  ⟨h 0 ^^ h 2 ^^ h 4, h 0 ^^ h 3 ^^ h 5, h 1 ^^ h 2 ^^ h 5, h 1 ^^ h 3 ^^ h 4⟩

def toggleTwin (p : Twin) (h : Bool) : Twin := (p.1 ^^ h,p.2 ^^ h)
def shiftActive (w : Active) (h : Fin 6 → Bool) : Active := fun m t => toggleTwin (w m t) (h m)
private def prefers (p : Triple Twin) (sp inv : Bool) := decide (cost (.odd sp inv) p=3)

def preference (w : Active) (inv : Bool) : Four :=
  ⟨prefers (w 0 false,w 2 false,w 4 false) true inv,
   prefers (w 0 true,w 3 false,w 5 false) false false,
   prefers (w 1 false,w 2 true,w 5 true) false false,
   prefers (w 1 true,w 3 true,w 4 true) false false⟩

private theorem cost_pref (p : Triple Twin) (sp inv : Bool) :
    cost (.odd sp inv) p=1+2*(prefers p sp inv).toNat := by
  rcases odd_cost p sp inv with one|three
  · simp [prefers,one]
  · simp [prefers,three]

private theorem pref_toggle (p q r : Twin) (x y z sp inv : Bool) :
    prefers (toggleTwin p x,toggleTwin q y,toggleTwin r z) sp inv =
      (prefers (p,q,r) sp inv ^^ (x ^^ y ^^ z)) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  obtain ⟨e,f⟩ := r
  exact (by decide : ∀ a b c d e f x y z sp inv : Bool,
    prefers (toggleTwin (a,b) x,toggleTwin (c,d) y,toggleTwin (e,f) z) sp inv =
      (prefers ((a,b),(c,d),(e,f)) sp inv ^^ (x ^^ y ^^ z))) a b c d e f x y z sp inv

theorem shift_preference (w : Active) (h : Fin 6 → Bool) (inv : Bool) :
    preference (shiftActive w h) inv = xorFour (preference w inv) (orientation h) := by
  simp only [preference,shiftActive,pref_toggle,xorFour,orientation]

theorem charge_from_preference (w : Active) (inv : Bool) :
    crossCharge w inv=4+2*countFour (preference w inv) := by
  simp only [crossCharge,cost_pref,preference,countFour]
  omega

def align (p q : Four) : Fin 6 → Bool :=
  let d := xorFour p q
  six false false false (d.b ^^ d.c) d.a d.c

private theorem align_bounds (p q : Four) :
    countFour q ≤ countFour (xorFour p (orientation (align p q)))+1 ∧
    countFour (xorFour p (orientation (align p q))) ≤ countFour q+1 := by
  obtain ⟨a,b,c,d⟩ := p
  obtain ⟨e,f,g,h⟩ := q
  exact (by decide : ∀ a b c d e f g h : Bool,
    let p := Four.mk a b c d
    let q := Four.mk e f g h
    countFour q ≤ countFour (xorFour p (orientation (align p q)))+1 ∧
    countFour (xorFour p (orientation (align p q))) ≤ countFour q+1) a b c d e f g h

theorem paired_cross_charge (w v : Active) (inv : Bool) :
    let h := align (preference w inv) (preference v inv)
    crossCharge v inv ≤ crossCharge (shiftActive w h) inv+2 ∧
    crossCharge (shiftActive w h) inv ≤ crossCharge v inv+2 := by
  dsimp only
  simp only [charge_from_preference,shift_preference]
  obtain ⟨left,right⟩ := align_bounds (preference w inv) (preference v inv)
  constructor <;> omega

theorem align_same_shift (p q r : Four) :
    align (xorFour q r) (xorFour p r)=align p q := by
  have commute : ∀ a b c : Bool, ((b ^^ c) ^^ (a ^^ c))=(a ^^ b) := by decide
  simp [align,xorFour,commute]

theorem align_self (p : Four) : align p p = fun _ => false := by
  funext m
  simp [align,xorFour,six]
  split <;> rfl

def profile (p : Four) := (List.range 64).map (fun h =>
  4+2*countFour (xorFour p (orientation (highBits h))))

private def histogram (xs : List Nat) := (xs.count 4,xs.count 6,xs.count 8,xs.count 10,xs.count 12)

private def evaluateCounts (h : Nat × Nat × Nat × Nat × Nat) (f : Nat → Nat) :=
  h.1*f 4+h.2.1*f 6+h.2.2.1*f 8+h.2.2.2.1*f 10+h.2.2.2.2*f 12

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem counts_checked : ∀ a b c d : Bool, let p := Four.mk a b c d
    histogram (profile p) = if oddFour p then (0,32,0,32,0) else (8,0,48,0,8) := by decide

private theorem total_counts (xs : List Nat) (f : Nat → Nat)
    (support : ∀ n ∈ xs, n=4 ∨ n=6 ∨ n=8 ∨ n=10 ∨ n=12) :
    total f xs=xs.count 4*f 4+xs.count 6*f 6+xs.count 8*f 8+xs.count 10*f 10+xs.count 12*f 12 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have tail := ih (fun n hn => support n (by simp [hn]))
    rcases support x (by simp) with h|h|h|h|h <;> subst x <;>
      simp [total,List.count_cons,tail,Nat.succ_mul] <;> omega

private theorem possible (p : Four) :
    let n := 4+2*countFour p
    n=4 ∨ n=6 ∨ n=8 ∨ n=10 ∨ n=12 := by
  obtain ⟨a,b,c,d⟩ := p
  exact (by decide : ∀ a b c d : Bool, let n := 4+2*countFour ⟨a,b,c,d⟩
    n=4 ∨ n=6 ∨ n=8 ∨ n=10 ∨ n=12) a b c d

/-- Exact counts of the 64 high assignments, valid for arbitrary integer weights. -/
theorem literal_gate_sum (w : Active) (inv : Bool) (weight : Nat → Nat) :
    total (fun h => weight (crossCharge (shiftActive w (highBits h)) inv)) (List.range 64) =
    if oddFour (preference w inv) then 32*weight 6+32*weight 10
    else 8*weight 4+48*weight 8+8*weight 12 := by
  let p := preference w inv
  have literal : total (fun h => weight (crossCharge (shiftActive w (highBits h)) inv)) (List.range 64)
      = total weight (profile p) := by
    simp only [profile,total_map,charge_from_preference,shift_preference,p]
  rw [literal,total_counts (profile p) weight (by
    intro n hn
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hn
    exact possible _)]
  change evaluateCounts (histogram (profile p)) weight = if oddFour p then _ else _
  have counts : histogram (profile p) = if oddFour p then (0,32,0,32,0) else (8,0,48,0,8) := by
    obtain ⟨a,b,c,d⟩ := p
    exact counts_checked a b c d
  rw [counts]
  split <;> simp [evaluateCounts]

end RobustLift.Positive
