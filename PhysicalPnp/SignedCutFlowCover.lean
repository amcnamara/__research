import PhysicalPnp.SignedCutFlowBranch
import Mathlib.Data.Nat.Log

/-! Exact signed Ising optimization parameterized by a supplied cover of the
negative records. Every cover coloring invokes the verified ordinary flow solver. -/
namespace PhysicalPnp.SignedCutFlow

structure Assignment (n : ℕ) where
  spin : Side n
  value : ℕ

structure Report (n : ℕ) where
  choice : Assignment n
  calls : ℕ
  work : ℕ

def combine (a b : Report n) : Report n :=
  ⟨if a.choice.value ≤ b.choice.value then a.choice else b.choice, a.calls+b.calls, a.work+b.work+1⟩

def enumerate : (k : ℕ) → (Side k → Report n) → Report n
  | 0, f => f Fin.elim0
  | k+1, f => combine (enumerate k fun b => f (Fin.cons false b)) (enumerate k fun b => f (Fin.cons true b))

theorem enum_winner (k : ℕ) (f : Side k → Report n) :
    ∃ b, (enumerate k f).choice = (f b).choice := by
  induction k with
  | zero => exact ⟨Fin.elim0, rfl⟩
  | succ k ih =>
    unfold enumerate combine
    split
    · obtain ⟨b, h⟩ := ih (fun b => f (Fin.cons false b))
      exact ⟨Fin.cons false b, h⟩
    · obtain ⟨b, h⟩ := ih (fun b => f (Fin.cons true b))
      exact ⟨Fin.cons true b, h⟩

theorem enum_le (k : ℕ) (f : Side k → Report n) (b : Side k) :
    (enumerate k f).choice.value ≤ (f b).choice.value := by
  induction k with
  | zero =>
    have eq : (Fin.elim0 : Side 0) = b := Subsingleton.elim _ _
    simp [enumerate, eq]
  | succ k ih =>
    let lo := enumerate k (fun b => f (Fin.cons false b))
    let hi := enumerate k (fun b => f (Fin.cons true b))
    have left : (combine lo hi).choice.value ≤ lo.choice.value := by
      unfold combine; split <;> dsimp only <;> omega
    have right : (combine lo hi).choice.value ≤ hi.choice.value := by
      unfold combine; split <;> dsimp only <;> omega
    cases h : b 0 with
    | false =>
      have e : Fin.cons false (Fin.tail b) = b := by rw [← h, Fin.cons_self_tail]
      exact (left.trans (ih (fun x => f (Fin.cons false x)) (Fin.tail b))).trans_eq
        (congrArg (fun x => (f x).choice.value) e)
    | true =>
      have e : Fin.cons true (Fin.tail b) = b := by rw [← h, Fin.cons_self_tail]
      exact (right.trans (ih (fun x => f (Fin.cons true x)) (Fin.tail b))).trans_eq
        (congrArg (fun x => (f x).choice.value) e)

theorem enum_counts (k : ℕ) (f : Side k → Report n) (w : ℕ) (cost : ∀ b, (f b).calls = 1 ∧ (f b).work ≤ w) :
    (enumerate k f).calls = 2^k ∧ (enumerate k f).work+1 ≤ 2^k*(w+1) := by
  induction k with
  | zero => simpa [enumerate] using cost Fin.elim0
  | succ k ih =>
    obtain ⟨lc, lw⟩ := ih (fun b => f (Fin.cons false b)) (fun b => cost _)
    obtain ⟨hc, hw⟩ := ih (fun b => f (Fin.cons true b)) (fun b => cost _)
    simp only [enumerate, combine, lc, hc, pow_succ]
    constructor
    · omega
    · rw [mul_right_comm]
      omega

/-- Unit probes, up to a whole vector copy per insertion, fresh index lists
for every frontier scan, and vector initialization and updates. This
coarse accounting treats numbered word operations as elementary. -/
def flowWork (r : Result n m) :=
  r.edgeProbes+r.pathProbes + (n+1)*r.insertions + ((n+1)*(m+1)+n+1)*r.searches +
    3*(m+1)*(r.value+1)

def flowBound (n m : ℕ) :=
  (m+1)*(n*m)+m*(m*m) + (n+1)*((m+1)*n) + ((n+1)*(m+1)+n+1)*(m+1) + 3*(m+1)*(m+1)

theorem flow_work_bound (G : Digraph n m) (s t : Fin n) (ne : s ≠ t) :
    flowWork (solve G s t) ≤ flowBound n m := by
  have h := (solve_spec G s t ne).2
  have v : (solve G s t).value ≤ m := by simpa using h.value
  have searches : (solve G s t).searches ≤ m+1 := by have := h.count; omega
  unfold flowWork flowBound
  gcongr
  · exact h.edges
  · exact h.paths
  · exact h.writes

/-- Save the raw signed endpoints once before branching. -/
def freeze (G : Signed n m) : Signed n m :=
  let records := Vector.ofFn fun e => (G.left e, G.right e, G.negative e)
  ⟨fun e => (read records e).1, fun e => (read records e).2.1, fun e => (read records e).2.2⟩

@[simp] theorem freeze_eq (G : Signed n m) : freeze G = G := by cases G; simp [freeze]

def preparation (n m k : ℕ) := 3*(n+1)*(k+1) + 4*(m+1)
def branchSetup (n m k : ℕ) := 4*(k+1)^2 + 16*(m+1) + 3*(n+1)

def leaf (G : Signed n m) (P : Pins n k) (bits : Side k) : Report n :=
  let b := read (Vector.ofFn bits)
  let out := branch G P b
  ⟨⟨color P b out.side, out.value⟩, 1, branchSetup n m k + flowWork out⟩

private theorem cache_bits (b : Side k) : read (Vector.ofFn b) = b := funext (read_ofFn b)

def optimize (G : Signed n m) (C : Vector (Fin n) k) : Report n :=
  let data := freeze G
  let pins := index C
  let best := enumerate k (leaf data pins)
  {best with work := best.work + preparation n m k}

theorem optimum_attained (G : Signed n m) (C : Vector (Fin n) k) (cover : Covers G C) :
    SignedCut.energy G (optimize G C).choice.spin = (optimize G C).choice.value := by
  obtain ⟨b, hb⟩ := enum_winner k (leaf G (index C))
  simp only [optimize, freeze_eq, hb, leaf, cache_bits]
  exact branch_value _ _ cover _

theorem optimum_le (G : Signed n m) (C : Vector (Fin n) k) (cover : Covers G C) (x : Side n) :
    (optimize G C).choice.value ≤ SignedCut.energy G x := by
  have h := enum_le k (leaf G (index C)) (fun i => x (read C i))
  simp only [leaf, cache_bits] at h
  simpa only [optimize, freeze_eq] using h.trans (branch_le G C cover x)

theorem counts (G : Signed n m) (C : Vector (Fin n) k) :
    (optimize G C).calls = 2^k ∧ (optimize G C).work ≤ preparation n m k +
      2^k*(branchSetup n m k + flowBound (n+2) (m*2) + 1) := by
  have h := enum_counts k (leaf G (index C)) (branchSetup n m k + flowBound (n+2) (m*2)) (by
    intro b
    exact ⟨rfl, Nat.add_le_add_left (flow_work_bound _ _ _ (terminals_ne n)) _⟩)
  simp only [optimize, freeze_eq]
  exact ⟨h.1, by have := h.2; omega⟩

/-- At logarithmic supplied cover size the factor counting all colorings
is bounded by a fixed power of the input size. -/
theorem logarithmic_work (G : Signed n m) (C : Vector (Fin n) k) {U d : ℕ}
    (pos : U ≠ 0) (small : k ≤ d*Nat.log 2 U) :
    (optimize G C).work ≤ preparation n m k + U^d*(branchSetup n m k + flowBound (n+2) (m*2) + 1) := by
  have power : 2^k ≤ U^d := calc
    2^k ≤ 2^(Nat.log 2 U*d) := Nat.pow_le_pow_right (by decide) (small.trans_eq (Nat.mul_comm _ _))
    _ = (2^Nat.log 2 U)^d := pow_mul _ _ _
    _ ≤ U^d := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos) d
  exact (counts G C).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ power) _)

/-- In the coordinates of flips from a supplied reference, the negative
records are precisely its currently broken bonds. -/
def relative (G : Signed n m) (x : Side n) : Signed n m :=
  ⟨G.left, G.right, fun e => decide (SignedCut.cost G x e ≠ 0)⟩

theorem relative_energy (G : Signed n m) (x y : Side n) :
    SignedCut.energy (relative G x) y = SignedCut.energy G (SignedCut.flip x y) := by
  have term (neg a b u v : Bool) :
      IsingSignedPatch.edgeCost (decide (IsingSignedPatch.edgeCost neg a b ≠ 0)) u v =
      IsingSignedPatch.edgeCost neg (a ^^ u) (b ^^ v) := by
    cases neg <;> cases a <;> cases b <;> cases u <;> cases v <;> rfl
  apply Finset.sum_congr rfl
  intro e _
  exact term _ _ _ _ _

def negativeCut (G : Signed n m) (x : Side n) (C : Vector (Fin n) k) : Option (Side n) :=
  let best := (optimize (relative G x) C).choice
  if best.value < SignedCut.energy G x then some best.spin else none

theorem negativeCut_spec (G : Signed n m) (x : Side n) (C : Vector (Fin n) k) (cover : Covers (relative G x) C) :
    (∀ S, negativeCut G x C = some S → SignedCut.weight G x S < 0) ∧
      (negativeCut G x C = none ↔ ∀ S, 0 ≤ SignedCut.weight G x S) := by
  let best := (optimize (relative G x) C).choice
  have attained : SignedCut.energy G (SignedCut.flip x best.spin) = best.value :=
    (relative_energy G x best.spin).symm.trans (optimum_attained _ _ cover)
  have least (S : Side n) : best.value ≤ SignedCut.energy G (SignedCut.flip x S) :=
    (optimum_le _ _ cover S).trans_eq (relative_energy G x S)
  change (∀ S, (if best.value < SignedCut.energy G x then some best.spin else none) = some S → _) ∧
    ((if best.value < SignedCut.energy G x then some best.spin else none) = none ↔ _)
  by_cases h : best.value < SignedCut.energy G x
  · simp only [if_pos h, Option.some.injEq, reduceCtorEq, false_iff]
    constructor
    · intro S eq
      subst S
      rw [SignedCut.weight_eq, attained]
      omega
    · intro nonneg
      have b := nonneg best.spin
      rw [SignedCut.weight_eq, attained] at b
      omega
  · simp only [if_neg h, reduceCtorEq, false_implies, implies_true, true_and, true_iff]
    intro S
    rw [SignedCut.weight_eq]
    have := least S
    omega

end PhysicalPnp.SignedCutFlow
