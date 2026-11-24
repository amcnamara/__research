import PhysicalPnp.ParityQueries
import PhysicalPnp.ClauseTriplePins
import Mathlib.Data.Nat.Choose.Bounds

/-! Hitting inputs for an algebraic-normal-form Boolean response. A set of
supports records the nonzero multilinear coefficients over GF(2). A list of
monomial occurrences can be normalized by cancellation. -/
namespace PhysicalPnp.HistoryBoundaryDegree

open scoped symmDiff

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Support (n : ℕ) := Finset (Fin n)
abbrev Polynomial (n : ℕ) := Finset (Support n)

def support (x : Bits n) : Support n := Finset.univ.filter (fun i => x i)
def vector (s : Support n) : Bits n := fun i => decide (i ∈ s)

@[simp] theorem support_vector (s : Support n) : support (vector s) = s := by
  ext i; simp [support,vector]

@[simp] theorem vector_support (x : Bits n) : vector (support x) = x := by
  funext i; simp [support,vector]

/-- A monomial is true exactly when its support is contained in the input's
true coordinates. The result is the parity of all those active monomials. -/
def value (p : Polynomial n) (s : Support n) : Bool := ParityQueries.reply p s.powerset

def Bounded (p : Polynomial n) (k : ℕ) := ∀ m ∈ p, m.card ≤ k

def DegreeAtMost (f : Bits n → Bool) (k : ℕ) : Prop :=
  ∃ p : Polynomial n, Bounded p k ∧ ∀ x, f x = value p (support x)

@[simp] theorem singleton_value (m s : Support n) : value {m} s = decide (m ⊆ s) := by
  rw [value,ParityQueries.reply_comm,ParityQueries.reply_singleton]
  simp

def normalize : List (Support n) → Polynomial n
  | [] => ∅
  | m::ms => {m} ∆ normalize ms

def xorList (ms : List (Support n)) (x : Bits n) : Bool :=
  ms.foldr (fun m v => decide (m ⊆ support x) ^^ v) false

theorem normalize_value (ms : List (Support n)) (x : Bits n) :
    value (normalize ms) (support x) = xorList ms x := by
  induction ms with
  | nil => simp [normalize,value,xorList]
  | cons m ms ih =>
    change ParityQueries.reply ({m} ∆ normalize ms) _ =
      (decide (m ⊆ support x) ^^ xorList ms x)
    rw [ParityQueries.reply_symmDiff]
    exact congrArg₂ Bool.xor (singleton_value m (support x)) ih

theorem list_degree (ms : List (Support n)) (k : ℕ) (size : ∀ m ∈ ms, m.card ≤ k) :
    DegreeAtMost (xorList ms) k := by
  refine ⟨normalize ms,?_,fun x => (normalize_value ms x).symm⟩
  induction ms with
  | nil => simp [Bounded,normalize]
  | cons m ms ih =>
    intro s hs
    rcases Finset.mem_symmDiff.mp hs with h|h
    · exact Finset.mem_singleton.mp h.1 ▸ size m List.mem_cons_self
    · exact ih (fun v hv => size v (List.mem_cons_of_mem _ hv)) s h.1

/-- On a minimal surviving term all other terms are false. The witness may
be chosen inside the original input's true coordinates. -/
theorem minimal_term (p : Polynomial n) (a : Support n) (live : (p ∩ a.powerset).Nonempty) :
    ∃ m ∈ p, m ⊆ a ∧ value p m = true := by
  obtain ⟨m,hm,small⟩ := (p ∩ a.powerset).exists_min_image Finset.card live
  obtain ⟨inP,within⟩ := Finset.mem_inter.mp hm
  have sub := Finset.mem_powerset.mp within
  refine ⟨m,inP,sub,?_⟩
  have unique : p ∩ m.powerset = {m} := by
    ext t
    constructor
    · intro h
      obtain ⟨ht,inside⟩ := Finset.mem_inter.mp h
      have inc := Finset.mem_powerset.mp inside
      apply Finset.mem_singleton.mpr
      exact Finset.eq_of_subset_of_card_le inc
        (small t (Finset.mem_inter.mpr ⟨ht,Finset.mem_powerset.mpr (inc.trans sub)⟩))
    · intro ht
      obtain rfl := Finset.mem_singleton.mp ht
      exact Finset.mem_inter.mpr ⟨inP,Finset.mem_powerset.mpr (Finset.Subset.rfl)⟩
  simp [value,ParityQueries.reply,unique]

theorem low_weight (f : Bits n → Bool) (k : ℕ) (degree : DegreeAtMost f k)
    (x : Bits n) (yes : f x=true) :
    ∃ s : Support n, s ⊆ support x ∧ s.card ≤ k ∧ f (vector s)=true := by
  obtain ⟨p,bound,eval⟩ := degree
  rw [eval x] at yes
  have live : (p ∩ (support x).powerset).Nonempty := by
    by_contra h
    simp [value,ParityQueries.reply,Finset.not_nonempty_iff_eq_empty.mp h] at yes
  obtain ⟨s,member,inc,found⟩ := minimal_term p (support x) live
  exact ⟨s,inc,bound s member,by simpa only [eval,support_vector] using found⟩

theorem satisfiable_iff (p : Polynomial n) : (∃ a : Support n, value p a=true) ↔ p.Nonempty := by
  constructor
  · rintro ⟨a,h⟩
    by_contra empty
    simp [value,Finset.not_nonempty_iff_eq_empty.mp empty] at h
  · intro occupied
    have allLive : (p ∩ (Finset.univ : Support n).powerset).Nonempty := by simpa using occupied
    obtain ⟨m,_,_,yes⟩ := minimal_term p Finset.univ allLive
    exact ⟨m,yes⟩

/-- A single degree-k monomial accepts at weight k and rejects every input
of smaller weight. This includes the constant monomial when k=0. -/
theorem sharp_weight (n k : ℕ) (fits : k ≤ n) :
    ∃ s : Support n, s.card=k ∧ Bounded {s} k ∧ value {s} s=true ∧
      ∀ a : Support n, a.card<k → value {s} a=false := by
  obtain ⟨s,_,size⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Support n)) (by simpa using fits)
  refine ⟨s,size,?_,by simp,?_⟩
  · simpa [Bounded] using size.le
  · intro a small
    have outside : ¬s ⊆ a := fun sub => by have h := Finset.card_le_card sub; omega
    simp [outside]

end PhysicalPnp.HistoryBoundaryDegree
