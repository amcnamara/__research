import Std

/-!
The local identities and uniform arithmetic used in the cubic sparse transfer.
The proof of the three cubic slice hypotheses and the global SAT self-reduction
are separate. Here false means binary zero, including for every padding port.
-/

namespace SparsePrismWeights

def zeroRow (a b c : Bool) := xor (xor a b) c = false

theorem taps (a b c u v : Bool) :
    (zeroRow a u v ∧ zeroRow b u v ∧ zeroRow c u v ∧ zeroRow a b c) ↔
    (a = false ∧ b = false ∧ c = false ∧ u = v) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> simp [zeroRow]

structure Triple where
  x : Bool
  y : Bool
  z : Bool

def valid (v : Triple) := zeroRow v.x v.y v.z

def link (v w : Triple) := zeroRow w.x v.y v.z ∧ zeroRow v.x w.y v.z

theorem same (v w : Triple) :
    valid v ∧ valid w ∧ link v w ↔ valid v ∧ w = v := by
  rcases v with ⟨a,b,c⟩
  rcases w with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [valid, link, zeroRow]

theorem chain (k : Nat) (v : Nat → Triple)
    (hrow : ∀ i, i < k → valid (v i)) (hlink : ∀ i, i+1 < k → link (v i) (v (i+1))) :
    ∀ i, i < k → v i = v 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    have hi : i < k := by omega
    exact ((same _ _).mp ⟨hrow i hi, hrow (i+1) h, hlink i h⟩).2.trans (ih hi)

def weight (v : Triple) : Nat := v.x.toNat + v.y.toNat + v.z.toNat

def mass (v : Nat → Triple) : Nat → Nat
  | 0 => 0
  | n+1 => mass v n + weight (v n)

theorem amplified (k : Nat) (v : Nat → Triple)
    (hrow : ∀ i, i < k → valid (v i)) (hlink : ∀ i, i+1 < k → link (v i) (v (i+1))) :
    mass v k = k * weight (v 0) := by
  have constant := chain k v hrow hlink
  suffices g : ∀ j, j ≤ k → mass v j = j * weight (v 0) from g k (by omega)
  intro j
  induction j with
  | zero => intro _; simp [mass]
  | succ j ih =>
    intro h
    rw [mass, ih (by omega), constant j (by omega), Nat.succ_mul]

/-- Each short check takes one tap per vacancy in each copy. A missing column
    occurrence takes one paired constraint. Three such constraints per block
    are replaced by six when a triple is amplified. -/
theorem incidence (m n e short missing groups triples copies pad : Nat)
    (rows : 3*m = e+short) (cols : 3*n = e+missing)
    (g : 2*m + n + triples = e+groups) (enough : triples ≤ copies) :
    (2*short + missing + 3*triples = 3*groups) ∧
    2*m + missing + 3*triples + 4*groups + (3*copies-2*triples) + pad =
      2*n + 5*groups + 3*copies + pad := by
  omega

/-- The cubic slice inequalities leave strict room above the two-error cutoff. -/
theorem cubic_slack (U δ a w : Nat) (pos : U > 0)
    (distance : 63 * U ≤ 64 * δ) (slices : 3 * δ ≤ 2 * a)
    (total : 3 * δ^2 * a ≤ 2 * w) : 17 * U^3 < 8*w := by
  have x := Nat.pow_le_pow_left distance 3
  rw [Nat.mul_pow, Nat.mul_pow] at x
  have y := Nat.mul_le_mul_left (3 * δ^2) slices
  have p : 3 * δ^2 * (3 * δ) = 9 * δ^3 := by
    rw [show 9 = 3*3 from rfl, Nat.pow_succ δ 2]
    ac_rfl
  have q : 3 * δ^2 * (2 * a) = 2 * (3 * δ^2 * a) := by ac_rfl
  rw [p,q] at y
  have z : 0 < U^3 := Nat.pow_pos pos
  omega

/-- k copies of the original 8b positions, D non-amplified columns and
    enough regular padding to total 8(kb+D). -/
theorem budget (k b D e w short odd : Nat)
    (positive : 0 < k) (copies : 128 * D ≤ k * (8*b))
    (small : e ≤ b) (heavy : 17 * b < 8*w)
    (reached : short ≤ k*e+D) (protectedBit : k*w ≤ odd) :
    (k * (8*b) + 8*D = 8*(k*b+D)) ∧
    (short ≤ k*b+D) ∧ 2*(k*b+D) < odd := by
  have h := Nat.mul_lt_mul_of_pos_left heavy positive
  have p := Nat.mul_le_mul_left k small
  rw [Nat.mul_left_comm k 17, Nat.mul_left_comm k 8] at h
  rw [Nat.mul_left_comm k 8] at copies ⊢
  omega

/-- The other marked-edge incidences consume at most one cut each.
    A selection of the marked bit spends one of the t positions. -/
theorem marked_vote (t wrong votes : Nat) (chosen : Bool)
    (cost : wrong + chosen.toNat ≤ t)
    (cut : if chosen then 2*t ≤ votes+wrong else votes ≤ wrong) :
    (t < votes ↔ chosen = true) := by
  cases chosen <;> simp at * <;> omega

#print axioms taps
#print axioms same
#print axioms chain
#print axioms amplified
#print axioms incidence
#print axioms cubic_slack
#print axioms budget
#print axioms marked_vote

/-- Adjacency on the capped distance labels in the graph with the marked
    edge removed. A loop or two far endpoints make no contribution. -/
def nearby (e : Nat × Nat) : Prop := e.1 ≤ e.2+1 ∧ e.2 ≤ e.1+1

def crosses (e : Nat × Nat) (i : Nat) : Bool :=
  xor (decide (e.1 ≤ i)) (decide (e.2 ≤ i))

def tally (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + (f n).toNat

theorem once (e : Nat × Nat) (h : nearby e) (n : Nat) :
    tally (crosses e) n ≤ 1 ∧
    (n ≤ e.1 → n ≤ e.2 → tally (crosses e) n = 0) := by
  unfold nearby at h
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally]
    by_cases h₁ : e.1 ≤ n <;> by_cases h₂ : e.2 ≤ n <;>
      simp [crosses, h₁, h₂] <;> omega

theorem toggle (f g : Nat → Bool) (n : Nat) :
    tally (fun i => xor (f i) (g i)) n ≤ tally f n + tally g n ∧
    tally g n ≤ tally f n + tally (fun i => xor (f i) (g i)) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally]
    cases f n <;> cases g n <;> simp <;> omega

/-- The lists contain the endpoint distances of every selected edge in
    the unknown history. XOR within each distance range depends only on
    the observed odd incidences. The marked endpoints have labels 0 and n. -/
def depths (n : Nat) (chosen : Bool) : List (Nat × Nat) → List Nat
  | [] => if chosen then [0,n] else []
  | e::es => e.1 :: e.2 :: depths n chosen es

def hit (i : Nat) : List Nat → Bool
  | [] => false
  | d::ds => xor (decide (d ≤ i)) (hit i ds)

def cuts (n : Nat) (chosen : Bool) (es : List (Nat × Nat)) (i : Nat) :=
  hit i (depths n chosen es)

theorem start (n : Nat) (b : Bool) (i : Nat) (h : i ≤ n) :
    tally (cuts n b []) i = i * b.toNat := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    have hi : ¬n ≤ i := by omega
    rw [tally, ih (by omega), Nat.succ_mul]
    cases b <;> simp [cuts, depths, hit, hi]

theorem cutTally (n : Nat) (b : Bool) (es : List (Nat × Nat))
    (near : ∀ e ∈ es, nearby e) :
    if b then n ≤ tally (cuts n b es) n + es.length
    else tally (cuts n b es) n ≤ es.length := by
  induction es with
  | nil => rw [start n b n (by omega)]; cases b <;> simp
  | cons e es ih =>
    have small := (once e (near e (by simp)) n).1
    have rest := ih (fun u hu => near u (by simp [hu]))
    have pair := toggle (crosses e) (cuts n b es) n
    have step : cuts n b (e::es) = (fun i => xor (crosses e i) (cuts n b es i)) := by
      funext i
      simp [cuts, depths, hit, crosses, Bool.xor_assoc]
    rw [step, List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at rest pair ⊢ <;> omega

theorem shell_read (t : Nat) (b : Bool) (es : List (Nat × Nat))
    (near : ∀ e ∈ es, nearby e) (cost : es.length + b.toNat ≤ t) :
    t < tally (cuts (2*t) b es) (2*t) ↔ b = true := by
  exact marked_vote t es.length _ b cost (cutTally (2*t) b es near)

#print axioms once
#print axioms toggle
#print axioms start
#print axioms cutTally
#print axioms shell_read

end SparsePrismWeights
