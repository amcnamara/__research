import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Adaptive readers of an otherwise hidden oracle. Each query may have
an arbitrary reply type, including an exact real number. A query carries
a finite set of labels it could distinguish from a common baseline.
Outside this set the two replies must agree. -/
namespace PhysicalPnp.UniqueProbeTranscript

/-- A well-founded query tree. Every realized path reaches a Boolean leaf.
Different replies can lead to different stopping times. -/
inductive Tree (Q R : Type*) where
  | leaf (answer : Bool)
  | ask (q : Q) (next : R→Tree Q R)

namespace Tree
variable {Q R T : Type*}

def run : Tree Q R→(Q→R)→Bool
  | .leaf answer,_ => answer
  | .ask q next, oracle => (next (oracle q)).run oracle

def trace : Tree Q R→(Q→R)→List (Q×R)
  | .leaf _,_ => []
  | .ask q next, oracle => (q,oracle q)::(next (oracle q)).trace oracle

def cost (tree : Tree Q R) (oracle : Q→R) : ℕ := (tree.trace oracle).length

/-- Agreement on the baseline path alone suffices, including the stopping time. -/
theorem replay (tree : Tree Q R) (base other : Q→R)
    (agree : ∀q r,(q,r)∈tree.trace base → other q=base q) :
    tree.trace other=tree.trace base ∧ tree.run other=tree.run base := by
  induction tree with
  | leaf ans => exact ⟨rfl,rfl⟩
  | ask q next ih =>
    have head := agree q (base q) (.head _)
    have tail := ih (base q) (fun j r mem=>agree j r (.tail _ mem))
    simp only [trace,run,head,tail.1,tail.2,and_self]

variable [DecidableEq T]

private def labels (cover : Q→Finset T) : List (Q×R)→Finset T
  | [] => ∅
  | (q,_)::ps => cover q ∪ labels cover ps

def covered (tree : Tree Q R) (cover : Q→Finset T) (oracle : Q→R) : Finset T :=
  labels cover (tree.trace oracle)

theorem mem_covered (tree : Tree Q R) (cover : Q→Finset T) (oracle : Q→R) (i : T) :
    i∈tree.covered cover oracle ↔ ∃p∈tree.trace oracle,i∈cover p.1 := by
  unfold covered
  generalize tree.trace oracle=path
  induction path with
  | nil => simp [labels]
  | cons p path ih => simp [labels,ih]

theorem coverage_bound (tree : Tree Q R) (cover : Q→Finset T) (oracle : Q→R) (k : ℕ)
    (per : ∀q,(cover q).card≤k) : (tree.covered cover oracle).card≤k*tree.cost oracle := by
  unfold covered cost
  generalize tree.trace oracle=path
  induction path with
  | nil => simp [labels]
  | cons p path ih =>
    calc
      _ ≤ (cover p.1).card+(labels cover path).card := Finset.card_union_le _ _
      _ ≤ k+k*path.length := Nat.add_le_add (per p.1) ih
      _ = k*(p::path).length := by simp [Nat.mul_add,Nat.add_comm]

end Tree
variable {T Q R : Type*} [DecidableEq T]

theorem miss (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (tree : Tree Q R) (i : T)
    (unseen : i∉tree.covered cover base) :
    tree.trace (yes i)=tree.trace base ∧ tree.run (yes i)=tree.run base := by
  apply tree.replay
  intro q r mem
  exact same i q (fun hit=>unseen ((tree.mem_covered cover base i).mpr ⟨(q,r),mem,hit⟩))

theorem must_hit (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (tree : Tree Q R) (i : T)
    (different : tree.run (yes i)≠tree.run base) : ∃p∈tree.trace base,i∈cover p.1 := by
  apply (tree.mem_covered cover base i).mp
  by_contra absent
  exact different (miss cover base yes same tree i absent).2

theorem all_covered [Fintype T] (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (tree : Tree Q R)
    (no : tree.run base=false) (good : ∀i,tree.run (yes i)=true) :
    tree.covered cover base=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  exact (tree.mem_covered cover base i).mpr (must_hit cover base yes same tree i (by rw [no,good]; decide))

theorem exact_count [Fintype T] (cover : Q→Finset T) (base : Q→R) (yes : T→Q→R)
    (same : ∀i q,i∉cover q → yes i q=base q) (one : ∀q,(cover q).card≤1) (tree : Tree Q R)
    (no : tree.run base=false) (good : ∀i,tree.run (yes i)=true) : Fintype.card T≤tree.cost base := by
  have bound := tree.coverage_bound cover base 1 one
  rwa [all_covered cover base yes same tree no good,Finset.card_univ,one_mul] at bound

end PhysicalPnp.UniqueProbeTranscript
