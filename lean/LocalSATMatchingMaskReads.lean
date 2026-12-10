import Std.Tactic

/-! Charge assignment-membership queries on the empty-source paths of adaptive
cell writers and of a decoder using one fixed legal matching mask. -/
namespace LocalSATMatchingMaskReads

inductive Reader where
  | done (answer : Bool)
  | ask (address : Nat) (no yes : Reader)

def run (table : Nat → Bool) : Reader → Bool
  | .done answer => answer
  | .ask i no yes => if table i then run table yes else run table no

def empty : Nat → Bool := fun _ => false

def singleton (w : Nat) : Nat → Bool := fun i => decide (w = i)

def emptyReads : Reader → List Nat
  | .done _ => []
  | .ask i no _ => i :: emptyReads no

theorem unseen (tree : Reader) (w : Nat) (miss : w ∉ emptyReads tree) :
    run (singleton w) tree = run empty tree := by
  induction tree with
  | done => rfl
  | ask i no yes ih _ =>
    have ne : w ≠ i := fun h => miss (by simp [emptyReads, h])
    have tail : w ∉ emptyReads no := fun h => miss (by simp [emptyReads, h])
    simpa [run, empty, singleton, ne] using ih tail

private theorem covered_length (names trace : List Nat) (unique : names.Nodup)
    (cover : ∀ w ∈ names, w ∈ trace) : names.length ≤ trace.length := by
  induction names generalizing trace with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have present := cover first (by simp)
    have bounded := ih (trace.erase first) tail (fun w hw =>
      (List.mem_erase_of_ne (show w ≠ first from fun eq => fresh (eq ▸ hw))).mpr
        (cover w (by simp [hw])))
    rw [List.length_erase_of_mem present] at bounded
    have pos : 0 < trace.length := List.length_pos_of_mem present
    simp only [List.length_cons]
    omega

/-- The public certificate is the empty board's named matching. It stays
legal when its original occupied entries remain present. Other cell writers,
their costs and their outputs play no part in this bound. -/
theorem price (N : Nat) (entries : List Reader) (decode : Reader)
    (legal : (Nat → Bool) → Prop)
    (persists : ∀ table, (∀ c ∈ entries, run table c = run empty c) → legal table)
    (no : run empty decode = false)
    (yes : ∀ w < N, legal (singleton w) → run (singleton w) decode = true) :
    N ≤ (entries.flatMap emptyReads).length + (emptyReads decode).length := by
  let queries := entries.flatMap emptyReads ++ emptyReads decode
  have all : ∀ w ∈ List.range N, w ∈ queries := by
    intro w hw
    apply Classical.byContradiction
    intro miss
    have stable : ∀ c ∈ entries, run (singleton w) c = run empty c := by
      intro c hc
      apply unseen
      intro h
      exact miss (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, h⟩))
    have terminal := unseen decode w (fun h => miss (List.mem_append_right _ h))
    have positive := yes w (List.mem_range.mp hw) (persists _ stable)
    rw [terminal, no] at positive
    contradiction
  simpa [queries] using covered_length (List.range N) queries List.nodup_range all

#print axioms unseen
#print axioms price

end LocalSATMatchingMaskReads
