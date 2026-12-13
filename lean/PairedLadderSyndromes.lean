import Std

namespace PairedLadderSyndromes

/-- Positions in the physical register have been arranged as disjoint pairs.
    The first endpoint, each target, and the vector of failed tests determine
    every second endpoint. The same operation computes the failed tests. -/
def change {ι : Type} (d first : ι → Bool) (x : ι → Bool) : ι → Bool :=
  fun i => xor (xor (d i) (first i)) (x i)

theorem recover {ι : Type} (d first x : ι → Bool) :
    change d first (change d first x) = x := by
  funext i
  simp only [change]
  cases d i <;> cases first i <;> cases x i <;> decide

def different (a b : Bool) : Nat := if a == b then 0 else 1

def cost (a b c d : Bool) : Nat := different a c + different b d

theorem repairCost (target a b : Bool) :
    cost a b a (xor target a) = (xor (xor target a) b).toNat := by
  cases target <;> cases a <;> cases b <;> decide

theorem minimum {ι : Type} (d a b c e : ι → Bool)
    (good : ∀ i, xor (c i) (e i) = d i) (rows : List ι) :
    (rows.map fun i => cost (a i) (b i) (a i) (xor (d i) (a i))).sum ≤
    (rows.map fun i => cost (a i) (b i) (c i) (e i)).sum := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons i rows ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    rw [← good i]
    cases a i <;> cases b i <;> cases c i <;> cases e i <;> decide

/-- Count syndromes in a parity class and sum their repair charges. -/
def stats : Nat → Bool → Nat × Nat
  | 0, odd => if odd then (0,0) else (1,0)
  | n+1, odd =>
    let p := stats n odd
    let q := stats n (!odd)
    (p.1 + q.1, p.2 + q.2 + q.1)

theorem count (k : Nat) (odd : Bool) : (stats (k+1) odd).1 = 2^k := by
  induction k generalizing odd with
  | zero => cases odd <;> decide
  | succ k ih =>
    rw [stats]
    simp only [ih, Nat.pow_succ]
    omega

theorem totalCost (k : Nat) (odd : Bool) :
    (stats (k+2) odd).2 = (k+2) * 2^k := by
  induction k generalizing odd with
  | zero => cases odd <;> decide
  | succ k ih =>
    rw [stats]
    change (stats (k+2) odd).2 + (stats (k+2) (!odd)).2 +
      (stats ((k+1)+1) (!odd)).1 = ((k+2)+1) * 2^(k+1)
    rw [ih, ih, count, Nat.succ_mul (k+2), Nat.pow_succ, ← Nat.mul_assoc]
    omega

#print axioms recover
#print axioms repairCost
#print axioms minimum
#print axioms count
#print axioms totalCost
end PairedLadderSyndromes
