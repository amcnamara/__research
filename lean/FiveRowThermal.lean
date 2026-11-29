import FiveRowLoss
import IndependentBlockSum

/-! Exact integer weights for the complete one-clause sum.
A failed printed row has weight a, a satisfied row b. For b > 0 division
by b to the number of printed rows gives the Boltzmann weight at t = a/b. -/

namespace FiveRow.Thermal

def chooseWeight (a b : Nat) (good : Bool) := if good then b else a

def rowsWeight (a b : Nat) (w : α → Bool) : List (Row α) → Nat
  | [] => 1
  | c :: cs => chooseWeight a b (c.first.truth w || c.second.truth w || c.third.truth w)
      * rowsWeight a b w cs

theorem rowsWeight_append (a b : Nat) (w : α → Bool) (cs ds : List (Row α)) :
    rowsWeight a b w (cs ++ ds) = rowsWeight a b w cs * rowsWeight a b w ds := by
  induction cs with
  | nil => simp [rowsWeight]
  | cons c cs ih => simp [rowsWeight, ih, Nat.mul_assoc]

theorem rowsWeight_eq (a b : Nat) (w : α → Bool) (cs : List (Row α)) :
    rowsWeight a b w cs = a ^ loss w cs * b ^ (cs.length - loss w cs) := by
  have bound : ∀ ls : List (Row α), loss w ls ≤ ls.length := by
    intro ls
    induction ls with
    | nil => exact Nat.le_refl _
    | cons c cs ih =>
      have hc : c.loss w ≤ 1 := by simp only [Row.loss, miss]; split <;> decide
      simp only [loss, List.length_cons]
      omega
  induction cs with
  | nil => simp [rowsWeight, loss]
  | cons c cs ih =>
    have h := bound cs
    simp only [rowsWeight, loss, List.length_cons, ih, Row.loss, miss, chooseWeight]
    cases hv : (c.first.truth w || c.second.truth w || c.third.truth w) with
    | false =>
      simp only [Bool.false_eq_true, if_false, Nat.one_add, Nat.succ_sub_succ_eq_sub,
        Nat.pow_succ]
      ac_rfl
    | true =>
      simp only [if_true, Nat.zero_add]
      have shift : cs.length + 1 - loss w cs = (cs.length - loss w cs) + 1 := by omega
      rw [shift, Nat.pow_succ]
      ac_rfl

def sumBit (f : Bool → Nat) := f false + f true

structure Arm (d : Printer) where
  right : Bool
  helper : Bool
  triangle : d = .decorated → Bool

def sumArm : (d : Printer) → (Arm d → Nat) → Nat
  | .bare, f => sumBit fun r => sumBit fun z => f ⟨r, z, fun h => nomatch h⟩
  | .decorated, f => sumBit fun r => sumBit fun z => sumBit fun y => f ⟨r, z, fun _ => y⟩

private theorem sumArm_mul (d : Printer) (f : Arm d → Nat) (k : Nat) :
    sumArm d (fun t => f t * k) = sumArm d f * k := by
  cases d <;> simp only [sumArm, sumBit, Nat.add_mul]

private theorem sumArm_left (d : Printer) (k : Nat) (f : Arm d → Nat) :
    sumArm d (fun t => k * f t) = k * sumArm d f := by
  cases d <;> simp only [sumArm, sumBit, Nat.mul_add]

def triple (u v w : α) : Slot → α
  | .first => u
  | .second => v
  | .third => w

def sectionBits (p : Slot → Bool) (e : Slot → Arm d) (pad : Bool) : Aux d → Bool
  | .path j => p j
  | .right j => (e j).right
  | .helper j => (e j).helper
  | .triangle j h => (e j).triangle h
  | .pad => pad

def literalMass (a b : Nat) (d : Printer) (i : Fin s) (c : Row α) (x : α → Bool)
    (root : Bool) :=
  sumBit fun p => sumBit fun q => sumBit fun r => sumBit fun pad =>
    sumArm d fun e => sumArm d fun f => sumArm d fun g =>
      rowsWeight a b (extend x root (fun _ => sectionBits (triple p q r) (triple e f g) pad))
        (block d i c)

def atom (a b : Nat) (d : Printer) (u v l : Bool) (e : Arm d) : Nat :=
  let w := chooseWeight a b
  let bare := w (u || !v || l) * w (!u || v || l) *
    w (u || !v || e.right) * w (!u || v || e.right) * w (l || e.right || e.helper)
  match d, e with
  | .bare, _ => bare
  | .decorated, e => bare * (w (u || v || e.triangle rfl) * w (!u || !v || !(e.triangle rfl)))

def closeAtom (a b : Nat) (u v p : Bool) : Nat :=
  let w := chooseWeight a b
  w (u || v || p) * w (!u || !v || p) * w (u || v || !p) * w (!u || !v || !p)

private theorem block_weight (a b : Nat) (d : Printer) (i : Fin s) (c : Row α) (x : α → Bool)
    (u p q r pad : Bool) (e f g : Arm d) :
    rowsWeight a b (extend x u (fun _ => sectionBits (triple p q r) (triple e f g) pad))
      (block d i c) =
    atom a b d u p (c.first.truth x) e * (atom a b d p q (c.second.truth x) f *
      (atom a b d q r (c.third.truth x) g * closeAtom a b u r pad)) := by
  cases d <;>
    simp [block, occurrence, packet, guards, decoration, triangles, closing, rowsWeight,
      extend, pos, neg, Literal.truth, sourceLiteral, sectionBits, triple, atom, closeAtom,
      Nat.mul_assoc]

/-- Sum of the four bare (or eight decorated) private choices at one occurrence. -/
def edgeTable (a b : Nat) (d : Printer) (lit flip : Bool) : Nat :=
  let bare := match lit, flip with
    | true, false => 4 * b^5
    | true, true => 2 * b^5 + 2 * a * b^4
    | false, false => 3 * b^5 + a * b^4
    | false, true => 2 * a * b^4 + a^2 * b^3 + a^3 * b^2
  match d with
  | .bare => bare
  | .decorated => bare * (if flip then 2 * b^2 else b^2 + a*b)

theorem sum_atom (a b : Nat) (d : Printer) (u v l : Bool) :
    sumArm d (atom a b d u v l) = edgeTable a b d l (u != v) := by
  have twice (x : Nat) : 2*x = x+x := by omega
  have thrice (x : Nat) : 3*x = x+x+x := by omega
  have four (x : Nat) : 4*x = x+x+x+x := by omega
  cases d <;> cases u <;> cases v <;> cases l <;>
    simp [sumArm, sumBit, atom, edgeTable, chooseWeight, Nat.pow_succ,
      twice, thrice, four, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] <;> omega

private theorem sumBit_left (k : Nat) (f : Bool → Nat) :
    sumBit (fun t => k * f t) = k * sumBit f := by simp [sumBit, Nat.mul_add]

def closingTable (a b : Nat) (different : Bool) := if different then b^4 else a*b^3

private theorem sum_close (a b : Nat) (u v : Bool) :
    sumBit (closeAtom a b u v) = 2 * closingTable a b (u != v) := by
  have twice (x : Nat) : 2*x = x+x := by omega
  cases u <;> cases v <;>
    simp [sumBit, closeAtom, chooseWeight, closingTable, Nat.pow_succ, twice,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private def differences (a b : Nat) (d : Printer) (x y z : Bool) :=
  sumBit fun i => sumBit fun j => sumBit fun k =>
    edgeTable a b d x i * edgeTable a b d y j * edgeTable a b d z k *
      closingTable a b (Bool.xor (Bool.xor i j) k)

/-- H excludes the freely summed pad. Its argument is the number of true literals. -/
def H (a b : Nat) (d : Printer) (j : Nat) :=
  differences a b d (decide (1 ≤ j)) (decide (2 ≤ j)) (decide (3 ≤ j))

def trueCount (c : Row α) (x : α → Bool) :=
  (c.first.truth x).toNat + (c.second.truth x).toNat + (c.third.truth x).toNat

private theorem sort_differences (a b : Nat) (d : Printer) (x y z : Bool) :
    differences a b d x y z = H a b d (x.toNat + y.toNat + z.toNat) := by
  cases x <;> cases y <;> cases z <;>
    simp +decide [H, differences, sumBit] <;> ac_rfl

theorem blockPartition (a b : Nat) (d : Printer) (i : Fin s) (c : Row α)
    (x : α → Bool) (root : Bool) : literalMass a b d i c x root = 2 * H a b d (trueCount c x) := by
  unfold literalMass
  simp only [block_weight, sumArm_left, sumArm_mul, sum_atom, sumBit_left, sum_close]
  rw [trueCount, ← sort_differences]
  cases root <;>
    simp [sumBit, differences, Nat.mul_add] <;> ac_rfl

/-- Both actual cold orbit odds lie strictly between 2⁻²⁵³ and 2⁻²⁵². -/
theorem coldParityOrbit (d : Printer) :
    let h := H 1 (2^256) d
    let even := h 0 * (h 2)^3
    let odd := (h 1)^3 * h 3
    2^252 * even < odd ∧ odd < 2^253 * even := by
  cases d <;> decide

end FiveRow.Thermal
#print axioms FiveRow.Thermal.coldParityOrbit
#print axioms FiveRow.Thermal.blockPartition
