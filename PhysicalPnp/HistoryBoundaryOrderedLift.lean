import PhysicalPnp.HistoryBoundaryMonotone
import PhysicalPnp.HistoryBoundaryCorrelations
import PhysicalPnp.ConeLoaderComparison
import Mathlib.Data.Fintype.Powerset

/-! Increasing propagation and an increasing observation can reproduce
every finite local verifier when the distinct input symbols remain
incomparable. Encode a definite cell as a singleton in a Boolean lattice. -/
namespace PhysicalPnp.HistoryBoundaryOrderedLift

attribute [local instance] LocalDevice.finiteState

def step [DecidableEq S] (R : Rule S) (l m r : Finset S) : Finset S :=
  l.biUnion (fun a => m.biUnion (fun b => r.image (R a b)))

theorem captures [DecidableEq S] (R : Rule S) (l m r : Finset S) (q : S) :
    q ∈ step R l m r ↔ ∃ a ∈ l, ∃ b ∈ m, ∃ c ∈ r, R a b c=q := by simp [step]

theorem ordered_step [DecidableEq S] (R : Rule S) {a b c x y z : Finset S}
    (left : a⊆x) (mid : b⊆y) (right : c⊆z) : step R a b c ⊆ step R x y z := by
  intro q h
  obtain ⟨u,hu,v,hv,w,hw,hit⟩ := (captures ..).mp h
  exact (captures ..).mpr ⟨u,left hu,v,mid hv,w,right hw,hit⟩

def observe (read : S → Bool) (s : Finset S) : Bool := decide (s.filter (fun q => read q)).Nonempty

theorem observed (read : S → Bool) (s : Finset S) : observe read s = true ↔ ∃ q ∈ s, read q=true := by
  simp [observe,Finset.Nonempty]

theorem ordered_read (read : S → Bool) {a b : Finset S} (sub : a⊆b) (yes : observe read a=true) :
    observe read b=true := by
  obtain ⟨q,mem,hit⟩ := (observed ..).mp yes
  exact (observed ..).mpr ⟨q,sub mem,hit⟩

def loading (D : LocalDevice) (o : Bool) (m : Mark) : Finset D.State := {D.load o m}

def lift (D : LocalDevice) [DecidableEq D.State] : LocalDevice where
  State := Finset D.State
  load := loading D
  tick := step D.tick
  read := observe D.read
  quiescent := by simp [step,loading,D.quiescent]

theorem alphabet (D : LocalDevice) [DecidableEq D.State] :
    Fintype.card (lift D).State = 2^Fintype.card D.State := Fintype.card_finset

theorem same (D : LocalDevice) [DecidableEq D.State] (x z : Word) (d : ℕ) (i : ℤ) :
    evolve (lift D).tick (Verification.loadPair (lift D) x z) d i =
      ({evolve D.tick (Verification.loadPair D x z) d i} : Finset D.State) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    change step D.tick _ _ _ = {D.tick _ _ _}
    rw [ih,ih,ih]
    simp [step]

theorem verdict (D : LocalDevice) [DecidableEq D.State] (x z : Word) (d : ℕ) :
    (lift D).read (evolve (lift D).tick (Verification.loadPair (lift D) x z) d 0) =
      D.read (evolve D.tick (Verification.loadPair D x z) d 0) := by
  rw [same]
  exact Bool.eq_iff_iff.mpr (by change observe D.read _ = true ↔ _; simp [observed])

theorem boundary_iff (D : LocalDevice) :
    (∀ o, loading D o .blank ⊆ loading D o (.bit true) ∧
      loading D o (.bit false) ⊆ loading D o (.bit true)) ↔
    ∀ o, D.load o .blank=D.load o (.bit true) ∧ D.load o (.bit false)=D.load o (.bit true) := by
  simp [loading]

theorem realizes_np {L : Language} (np : InNP L) :
    ∃ (D : LocalDevice) (dec : DecidableEq D.State) (s p : Polynomial ℕ), ∀ x,
      L x = true ↔ ∃ z : Word, z.length ≤ s.eval x.length ∧
        (@lift D dec).read (evolve (@lift D dec).tick (Verification.loadPair (@lift D dec) x z) (p.eval x.length) 0)=true := by
  classical
  obtain ⟨D,s,p,checks⟩ := np_subset_localNP np
  refine ⟨D,inferInstance,s,p,fun x => ?_⟩
  simpa only [verdict] using checks x

open HistoryBoundaryCorrelations (xorRule possibleRule seed)

def range (possible : Bool) : Finset Bool := if possible then {false,true} else {false}

theorem xor_range (l m r : Bool) : step xorRule (range l) (range m) (range r) = range (l||r) := by
  cases l <;> cases m <;> cases r <;> decide

theorem range_evolution (u : ℤ → Bool) (d : ℕ) (i : ℤ) :
    evolve (step xorRule) (fun j => range (u j)) d i = range (evolve possibleRule u d i) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp only [evolve,tickLine,ih,xor_range,possibleRule]

/-- Feeding simultaneous sets of possible witness values into the same
ordered gate creates a spurious accepting value on the XOR control. -/
theorem joined_false_positive (k : ℕ) (large : 2≤k) :
    HistoryCNF.binarySATLanguage (HistoryBoundaryCorrelations.file k) = false ∧
      true ∈ evolve (step xorRule) (fun j => range (seed j)) (2^k) 0 := by
  obtain ⟨no,yes⟩ := HistoryBoundaryCorrelations.false_positive k large
  exact ⟨no,by rw [range_evolution,yes]; decide⟩

end PhysicalPnp.HistoryBoundaryOrderedLift
