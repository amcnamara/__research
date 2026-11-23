import PhysicalPnp.WarmCavityMaterializeBits
import PhysicalPnp.WarmCavityMaterializeCost
import PhysicalPnp.WarmCavityMessagesReadout

/-! The same charged graph interpreter can use physical-width bit words for
every message operation. Its output is the unreduced binary numerator and
denominator of the approximate spin probability. No rational normalization
or division is performed by the algorithm. -/

namespace PhysicalPnp.WarmCavityMaterialize

open WarmCavityGraph (Graph Node Port classify)
open WarmCavityMessages (Weights)

def binary (W : ℕ) : ALU (Word W) := ⟨Word.ofNat W,Word.add,Word.mul⟩

def PairMod (x : Word W × Word W) (y : Weights) :=
  x.1.value ≡ y.1 [MOD 2^W] ∧ x.2.value ≡ y.2 [MOD 2^W]

private theorem times_mod {a b : Word W × Word W} {c d : Weights} (ac : PairMod a c) (bd : PairMod b d) :
    PairMod (times (binary W) a b) (times native c d) :=
  ⟨(Word.mul_mod ..).trans (ac.1.mul bd.1),(Word.mul_mod ..).trans (ac.2.mul bd.2)⟩

private theorem send_mod {x : Word W × Word W} {y : Weights} (s : Bool) (h : PairMod x y) :
    PairMod (send (binary W) s x) (send native s y) := by
  have mul (c : ℕ) (a : Word W) (b : ℕ) (p : a.value ≡ b [MOD 2^W]) :
      (Word.mul (Word.ofNat W c) a).value ≡ c*b [MOD 2^W] :=
    (Word.mul_mod ..).trans ((Word.ofNat_mod W c).mul p)
  have same := (Word.add_mod ..).trans ((mul 4 x.1 _ h.1).add (mul 3 x.2 _ h.2))
  have diff := (Word.add_mod ..).trans ((mul 3 x.1 _ h.1).add (mul 4 x.2 _ h.2))
  cases s
  · exact ⟨same,diff⟩
  · exact ⟨diff,same⟩

private theorem scan_mod [DecidableEq V] (W : ℕ) (v : V) (G : Graph V) :
    PairMod (scan (binary W) v G).value.field (scan native v G).value.field := by
  induction G with
  | nil => exact ⟨Word.ofNat_mod W 1,Word.ofNat_mod W 1⟩
  | cons t ts ih =>
    cases z : classify v t with
    | keep t => simpa only [scan,z] using ih
    | port p => simpa only [scan,z] using ih
    | localField h =>
      simp only [scan,z]
      exact times_mod (c:=(h.off,h.on)) ⟨Word.ofNat_mod W _,Word.ofNat_mod W _⟩ ih

private theorem collect_mod {W : ℕ} (a : Node V → Work (Word W × Word W)) (b : Node V → Work Weights)
    (h : ∀ u, PairMod (a u).value (b u).value) (ps : List (Bool × Node V)) :
    PairMod (collect (binary W) a ps).value (collect native b ps).value := by
  induction ps with
  | nil => exact ⟨Word.ofNat_mod W 1,Word.ofNat_mod W 1⟩
  | cons p ps ih => exact times_mod (send_mod p.1 (h p.2)) ih

theorem run_mod [DecidableEq V] (W d : ℕ) (u : Node V) :
    PairMod (run (binary W) d u).value (run native d u).value := by
  induction d generalizing u with
  | zero => exact ⟨Word.ofNat_mod W 1,Word.ofNat_mod W 1⟩
  | succ d ih =>
    simp only [run]
    apply times_mod (scan_mod W u.2 u.1)
    obtain ⟨c,p⟩ := scan_layout (binary W) u.2 u.1
    obtain ⟨c',p'⟩ := scan_layout native u.2 u.1
    rw [c,p,c',p']
    exact collect_mod _ _ ih _

/-- One further width-sized addition returns a numerator and denominator.
The denominator is encoded directly and need not be a power of two. -/
def fraction [DecidableEq V] (W d : ℕ) (u : Node V) : Work (Word W × Word W) :=
  let result := run (binary W) d u
  ⟨(result.value.1,Word.add result.value.1 result.value.2), result.ticks+4⟩

def width (m d : ℕ) := (2*m+12)*5^d+2

theorem exact_fraction [DecidableEq V] (m d : ℕ) (u : Node V) (size : u.1.length ≤ m)
    (degree : ∀ v,WarmCavityGraph.degree u.1 v ≤ 4) (small : WarmCavityGraph.Small u.1) :
    let q := fraction (width m d) d u
    let x := (run native d u).value
    q.value.1.value = x.1 ∧ q.value.2.value = x.1+x.2 := by
  let n := (2*m+12)*5^d
  have h := run_mod (width m d) d u
  have cap := native_weight_bound m d u size degree small
  change (run native d u).value.1 ≤ 2^n ∧ (run native d u).value.2 ≤ 2^n at cap
  have positive : 0 < (2:ℕ)^n := by positivity
  have range : 2^(width m d) = 2^n*4 := by change 2^(n+2)=_; rw [pow_add]; rfl
  have lo : (run native d u).value.1 < 2^(width m d) := by rw [range]; omega
  have sum : (run native d u).value.1 + (run native d u).value.2 < 2^(width m d) := by rw [range]; omega
  exact ⟨Word.exact_of_mod _ h.1 lo,Word.exact_of_mod _ ((Word.add_mod ..).trans (h.1.add h.2)) sum⟩

/-- Rational interpretation of the binary output. Only the two word values
are produced by the device. -/
def interpreted (w : Word W × Word W) : ℚ := (w.1.value:ℚ)/w.2.value

theorem fraction_error [Fintype V] [DecidableEq V] (m K : ℕ) (hk : 0 < K) (u : Node V)
    (size : u.1.length ≤ m) (degree : ∀ v,WarmCavityGraph.degree u.1 v ≤ 4) (small : WarmCavityGraph.Small u.1) :
    |interpreted (fraction (width m (WarmCavityMessages.levels K)) (WarmCavityMessages.levels K) u).value -
      1/(1+WarmCavityGraph.odds u.1 u.2)| ≤ (1:ℚ)/K := by
  let root : WarmCavityGraph.BoundedNode V := ⟨u,degree⟩
  have ⟨lo,den⟩ := exact_fraction m (WarmCavityMessages.levels K) u size degree small
  have h := WarmCavityMessages.rational_zero_error (WarmCavityGraph.boundedTree V) WarmCavityGraph.branching
    (fun v => ⟨(WarmCavityGraph.remove v.val.2 v.val.1).field.off_pos,(WarmCavityGraph.remove v.val.2 v.val.1).field.on_pos⟩)
    (fun v => WarmCavityGraph.odds v.val.1 v.val.2) (fun _ => WarmCavityGraph.odds_pos ..)
    WarmCavityGraph.bounded_recursion K hk root
  simp only [interpreted,lo,den,Nat.cast_add]
  change |_ / _ - 1/(1+_)| ≤ _
  rw [run_bounded_eq _ root]
  exact h

theorem word_width_polynomial (m K : ℕ) (hk : 0 < K) :
    width m (WarmCavityMessages.levels K) ≤ (2*m+12)*(8^7*K^6)+2 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (WarmCavityMessages.levels_polynomial K hk)) _

end PhysicalPnp.WarmCavityMaterialize
