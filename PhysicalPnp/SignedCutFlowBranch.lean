import PhysicalPnp.SignedCut
import PhysicalPnp.SignedCutFlowSolver

/-! A fixed coloring of a negative-bond vertex cover converts each signed
record into one undirected ferromagnetic record, represented by two directed arcs. -/
namespace PhysicalPnp.SignedCutFlow

abbrev Signed (n m : ℕ) := SignedCut.Network (Fin n) (Fin m)
abbrev Pins (n k : ℕ) := Vector (Option (Fin k)) n

def locate (C : Vector (Fin n) k) (v : Fin n) :=
  (List.finRange k).find? (fun i => decide (read C i = v))

def index (C : Vector (Fin n) k) : Pins n k := Vector.ofFn (locate C)

theorem locate_sound (C : Vector (Fin n) k) {v i} (hit : locate C v = some i) : read C i = v := by
  simpa [locate] using List.find?_some hit

theorem locate_none (C : Vector (Fin n) k) (v : Fin n) :
    locate C v = none ↔ ∀ i, read C i ≠ v := by simp [locate, List.find?_eq_none, List.mem_finRange]

def Covered (G : Signed n m) (P : Pins n k) : Prop :=
  ∀ e, G.negative e = true → read P (G.left e) ≠ none ∨ read P (G.right e) ≠ none

def Covers (G : Signed n m) (C : Vector (Fin n) k) : Prop := Covered G (index C)

theorem covers_iff (G : Signed n m) (C : Vector (Fin n) k) : Covers G C ↔
    ∀ e, G.negative e = true → (∃ i, read C i = G.left e) ∨ ∃ i, read C i = G.right e := by
  simp [Covers, Covered, index, locate_none]

def source (n : ℕ) : Fin (n+2) := ⟨n, by omega⟩
def sink (n : ℕ) : Fin (n+2) := ⟨n+1, by omega⟩
def free (v : Fin n) : Fin (n+2) := ⟨v.val, by omega⟩
def terminal (n : ℕ) (b : Bool) : Fin (n+2) := if b then source n else sink n

theorem terminals_ne (n : ℕ) : source n ≠ sink n := by
  intro eq
  have := congrArg Fin.val eq
  simp [source, sink] at this

def extend (x : Side n) (v : Fin (n+2)) :=
  if old : v.val < n then x ⟨v.val, old⟩ else decide (v.val = n)

@[simp] theorem extend_free (x : Side n) (v : Fin n) : extend x (free v) = x v := by
  simp [extend, free, v.isLt]

@[simp] theorem extend_source (x : Side n) : extend x (source n) = true := by simp [extend, source]
@[simp] theorem extend_sink (x : Side n) : extend x (sink n) = false := by simp [extend, sink]

def color (P : Pins n k) (b : Side k) (q : Side (n+2)) (v : Fin n) :=
  match read P v with
  | none => q (free v)
  | some i => b i

def endpoint (v : Fin n) (p : Option (Fin k)) (b : Side k) (neg : Bool) : Fin (n+2) :=
  match p with
  | none => free v
  | some i => terminal n (if neg then !(b i) else b i)

def ends (G : Signed n m) (P : Pins n k) (b : Side k) (e : Fin m) :=
  let l := read P (G.left e)
  (endpoint (G.left e) l b (G.negative e),
   endpoint (G.right e) (read P (G.right e)) b (G.negative e && l.isNone))

private theorem mismatch_flip (a b : Bool) : HotChain.mismatch (!a) b = HotChain.mismatch a (!b) := by
  cases a <;> cases b <;> rfl

theorem term_eq (G : Signed n m) (P : Pins n k) (covered : Covered G P) (b : Side k)
    (q : Side (n+2)) (hs : q (source n) = true) (ht : q (sink n) = false) (e : Fin m) :
    HotChain.mismatch (q (ends G P b e).1) (q (ends G P b e).2) =
    SignedCut.cost G (color P b q) e := by
  have pin (v : Bool) : q (terminal n v) = v := by cases v <;> simp [terminal, hs, ht]
  have cover := covered e
  cases l : read P (G.left e) <;> cases r : read P (G.right e) <;> cases g : G.negative e <;>
    simp [ends, endpoint, SignedCut.cost, color, IsingSignedPatch.edgeCost, l, r, g, pin, mismatch_flip]
  simp [l, r, g] at cover

def directedEnds (E : Fin m → Fin a × Fin a) (j : Fin (m*2)) :=
  let p : Fin m × Fin 2 := finProdFinEquiv.symm j
  if p.2 = 0 then E p.1 else (E p.1).swap

def double (E : Fin m → Fin a × Fin a) : Digraph a (m*2) :=
  ⟨fun j => (directedEnds E j).1, fun j => (directedEnds E j).2⟩

private theorem directed_pair (E : Fin m → Fin a × Fin a) (i : Fin m × Fin 2) :
    directedEnds E (finProdFinEquiv i) = if i.2 = 0 then E i.1 else (E i.1).swap := by
  unfold directedEnds
  simp only [Equiv.symm_apply_apply]

private theorem crossing (a b : Bool) : cross a b + cross b a = HotChain.mismatch a b := by
  cases a <;> cases b <;> rfl

theorem double_cap (E : Fin m → Fin a × Fin a) (q : Side a) :
    cap (double E) q = ∑ e, HotChain.mismatch (q (E e).1) (q (E e).2) := by
  unfold cap
  rw [← finProdFinEquiv.sum_comp (fun j : Fin (m*2) => cross (q ((double E).tail j)) (q ((double E).head j))),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.sum_univ_two]
  simpa only [double, directed_pair, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)] using
    crossing (q (E e).1) (q (E e).2)

def branchGraph (G : Signed n m) (P : Pins n k) (b : Side k) := double (ends G P b)

theorem branch_cap (G : Signed n m) (P : Pins n k) (covered : Covered G P) (b : Side k)
    (q : Side (n+2)) (hs : q (source n) = true) (ht : q (sink n) = false) :
    cap (branchGraph G P b) q = SignedCut.energy G (color P b q) := by
  rw [branchGraph, double_cap]
  exact Finset.sum_congr rfl fun e _ => term_eq G P covered b q hs ht e

def branch (G : Signed n m) (P : Pins n k) (b : Side k) :=
  solve (branchGraph G P b) (source n) (sink n)

theorem branch_value (G : Signed n m) (P : Pins n k) (covered : Covered G P) (b : Side k) :
    SignedCut.energy G (color P b (branch G P b).side) = (branch G P b).value := by
  have cert := (solve_spec (branchGraph G P b) _ _ (terminals_ne n)).1
  exact (branch_cap G P covered b _ cert.source cert.sink).symm.trans cert.tight

theorem recover (C : Vector (Fin n) k) (x : Side n) :
    color (index C) (fun i => x (read C i)) (extend x) = x := by
  funext v
  cases h : locate C v with
  | none => simp [color, index, h]
  | some i => simp [color, index, h, locate_sound C h]

theorem branch_le (G : Signed n m) (C : Vector (Fin n) k) (cover : Covers G C) (x : Side n) :
    (branch G (index C) (fun i => x (read C i))).value ≤ SignedCut.energy G x := by
  let b := fun i => x (read C i)
  let H := branchGraph G (index C) b
  have bound := minimum_cut H (source n) (sink n) (terminals_ne n) (extend x) (extend_source x) (extend_sink x)
  rw [(solve_spec H _ _ (terminals_ne n)).1.tight] at bound
  have eq := branch_cap G (index C) cover b (extend x) (extend_source x) (extend_sink x)
  rw [show color (index C) b (extend x)=x from recover C x] at eq
  exact bound.trans_eq eq

end PhysicalPnp.SignedCutFlow
