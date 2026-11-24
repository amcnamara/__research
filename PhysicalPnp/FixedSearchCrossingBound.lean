import PhysicalPnp.FixedSearchCrossing
import PhysicalPnp.FixedSearchCrossingFiles
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-! Counting transcripts of a single head over the gap in a valid binary
SAT file. The lower bound holds for every machine deciding the two-unit
promise, including the explicit native polynomial-time language above. -/
namespace PhysicalPnp.FixedSearch.Crossing

open Files (Payload file cuts)

private theorem short_count {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] (f : A → List C)
    (inj : Function.Injective f) (r : ℕ) :
    (Finset.univ.filter (fun a => (f a).length<r)).card≤(Fintype.card (Option C))^r := by
  let short := Finset.univ.filter (fun a => (f a).length<r)
  let pack (a : ↥short) (j : Fin r) := (f a.val)[j.val]?
  have distinct : Function.Injective pack := by
    intro a b eq
    apply Subtype.ext
    apply inj
    apply List.ext_getElem?
    intro i
    by_cases atIndex : i<r
    · exact congrFun eq ⟨i,atIndex⟩
    · have ha := (Finset.mem_filter.mp a.property).2
      have hb := (Finset.mem_filter.mp b.property).2
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective pack distinct

/-- If the set of short padded control records can accommodate at most
half the payloads, at least half must pay for r or more crossings. -/
private theorem charged {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] (f : A → List C)
    (inj : Function.Injective f) (r : ℕ) (few : 2*(Fintype.card (Option C))^r≤Fintype.card A) :
    Fintype.card A*r≤2*∑a,(f a).length := by
  let short := Finset.univ.filter (fun a => (f a).length<r)
  let long := Finset.univ \ short
  have small : short.card ≤ (Fintype.card (Option C))^r := short_count f inj r
  have partition : long.card+short.card=Fintype.card A := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ short)
  have half : Fintype.card A ≤ 2*long.card := by omega
  have mass : long.card*r≤∑a,(f a).length := calc
    _ = ∑ _a ∈ long,r := by simp
    _ ≤ ∑ a ∈ long,(f a).length := Finset.sum_le_sum (fun a ha => by
      have missing := (Finset.mem_sdiff.mp ha).2
      exact Nat.le_of_not_gt (fun lt => missing (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)))
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ long)
  simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right r half).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 mass)

theorem initial_splice (M : Machine) (a b : Payload n) (k : ℤ) (hk : k∈cuts n) :
    splice M k (side k 0) (M.initial (file a a) []) (M.initial (file b b) [])=M.initial (file a b) [] := by
  have gap := Finset.mem_Ico.mp hk
  have left : side k 0=false := decide_eq_false (by omega)
  simp only [left,splice,Machine.initial,Machine.Config.mk.injEq,true_and]
  funext i
  by_cases h : i<k
  · simp only [side,not_le.mpr h,decide_false,if_true,Files.before a b k hk i h]
  · have hi := not_lt.mp h
    simp only [side,hi,decide_true,Bool.true_eq_false,if_false,Files.after a b k hk i hi]

/-- Every diagonal input produces a different crossing record at each
separating cut, even when its actual time depends on the input. -/
theorem distinct (M : Machine) (n : ℕ) (elapsed : Payload n→ℕ)
    (no : ∀ a,(M.run (M.initial (file a a) []) (elapsed a)).control=.halt false)
    (yes : ∀ a b : Payload n,a≠b → ∃t,(M.run (M.initial (file a b) []) t).control=.halt true)
    (k : ℤ) (hk : k∈cuts n) :
    Function.Injective (fun a => record M k (M.initial (file a a) []) (elapsed a)) := by
  intro a b eq
  by_contra ne
  obtain ⟨v,accept⟩ := yes a b ne
  obtain ⟨u,reject⟩ := splice_halts M k (M.initial (file a a) []) (M.initial (file b b) [])
    (elapsed a) (elapsed b) false rfl (no a) (no b) eq
  change (M.run (splice M k (side k 0) (M.initial (file a a) []) (M.initial (file b b) [])) u).control=.halt false at reject
  rw [initial_splice M a b k hk] at reject
  exact Bool.false_ne_true (M.halt_unique _ reject accept)

/-- One extra symbol marks the unused slots of a short record. The
numerical constant depends only on this machine's finite control. -/
def alphabet (M : Machine) := Fintype.card (Option (Control M.extraStates))
def bits (M : Machine) := (alphabet M).size

theorem alphabet_eq (M : Machine) : alphabet M=M.extraStates+4 := by
  let e : Control M.extraStates ≃ (Fin (M.extraStates+1) ⊕ Bool) :=
    ⟨fun | .live q => .inl q | .halt b => .inr b,
     fun | .inl q => .live q | .inr b => .halt b,
     fun a => by cases a <;> rfl,fun a => by cases a <;> rfl⟩
  simp [alphabet,Fintype.card_congr e]

private theorem payload_card (n : ℕ) : Fintype.card (Payload n)=2^n := by simp [Payload,Fintype.card_fun]

/-- A finite average-case lower bound over all native diagonal inputs.
The two sums charge actual crossing entries and actual native transitions. -/
theorem total_time (M : Machine) (n r : ℕ) (elapsed : Payload n→ℕ)
    (no : ∀ a,(M.run (M.initial (file a a) []) (elapsed a)).control=.halt false)
    (yes : ∀ a b : Payload n,a≠b → ∃t,(M.run (M.initial (file a b) []) t).control=.halt true)
    (few : 2*(alphabet M)^r≤2^n) :
    2^n*(n*r)≤2*∑ a,elapsed a := by
  let trace k (a : Payload n) := record M k (M.initial (file a a) []) (elapsed a)
  have lower (k : ℤ) (hk : k∈cuts n) : 2^n*r≤2*∑a,(trace k a).length := by
    rw [←payload_card]
    apply charged (trace k) (distinct M n elapsed no yes k hk)
    simpa only [payload_card] using few
  calc
    _ = ∑ _k ∈ cuts n, 2^n*r := by simp [Files.cut_count]; ring
    _ ≤ ∑ k ∈ cuts n, 2*∑a,(trace k a).length := Finset.sum_le_sum lower
    _ = 2*∑ a,∑ k ∈ cuts n,(trace k a).length := by rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun a _ => total_crossings M _ _ _))

private theorem budget (M : Machine) (n : ℕ) (positive : 0<n) : 2*(alphabet M)^((n-1)/bits M)≤2^n := by
  let w := bits M
  let r := (n-1)/w
  have room : alphabet M≤2^w := (Nat.lt_size_self _).le
  have accounted : w*r+1≤n := by
    have h := Nat.div_mul_le_self (n-1) w
    rw [Nat.mul_comm] at h
    change w*((n-1)/w)+1≤n
    omega
  calc
    _ ≤ 2*(2^w)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)
    _ = 2^(w*r+1) := by rw [←pow_mul,pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) accounted

/-- Uniform quadratic lower on some diagonal input, measured up to its
first halting step. The conclusion applies to every halting time on that
particular word. The actual file length is 8n+11. -/
theorem quadratic (M : Machine) (n : ℕ) (positive : 0<n)
    (decides : ∀ a b : Payload n, ∃t,(M.run (M.initial (file a b) []) t).control=.halt (decide (a≠b))) :
    ∃a : Payload n, ∀t,(M.run (M.initial (file a a) []) t).control=.halt false →
      n*((n-1)/bits M)≤2*t := by
  classical
  have no (a : Payload n) : ∃t,(M.run (M.initial (file a a) []) t).control=.halt false := by simpa using decides a a
  have yes (a b : Payload n) (ne : a≠b) : ∃t,(M.run (M.initial (file a b) []) t).control=.halt true := by
    simpa [ne] using decides a b
  let elapsed (a : Payload n) := Nat.find (no a)
  let r := (n-1)/bits M
  have sum := total_time M n r elapsed (fun a => Nat.find_spec (no a)) yes (budget M n positive)
  obtain ⟨a,_,maximum⟩ := Finset.exists_max_image Finset.univ elapsed Finset.univ_nonempty
  have ceiling : (∑v,elapsed v)≤2^n*elapsed a := calc
    _ ≤ ∑ _v : Payload n,elapsed a := Finset.sum_le_sum (fun v hv => maximum v hv)
    _ = _ := by simp [payload_card]
  have c := sum.trans (Nat.mul_le_mul_left 2 ceiling)
  have bound : n*r≤2*elapsed a := by
    apply Nat.le_of_mul_le_mul_left (c:=2^n) _ (Nat.pow_pos (by decide : 0<2))
    simpa only [Nat.mul_left_comm] using c
  exact ⟨a, fun t ht => bound.trans (Nat.mul_le_mul_left _ (Nat.find_min' (no a) ht))⟩

/-- Applies directly to any ordinary native raw-SAT decider, however it
computes its answer. No clock assumption is required. -/
theorem raw_sat (M : Machine)
    (decides : ∀x,∃t,(M.run (M.initial x []) t).control=.halt (HistoryCNF.binarySATLanguage x))
    (n : ℕ) (positive : 0<n) :
    ∃a : Payload n, ∀t,(M.run (M.initial (file a a) []) t).control=.halt false →
      n*((n-1)/bits M)≤2*t := by
  apply quadratic M n positive
  intro a b
  simpa only [Files.sat] using decides (file a b)

theorem inP_control : InP Files.easy ∧ ∀ (M : Machine),
    (∀x,∃t,(M.run (M.initial x []) t).control=.halt (Files.easy x)) →
    ∀ n : ℕ, 0<n → ∃a : Payload n, ∀t,(M.run (M.initial (file a a) []) t).control=.halt false →
      n*((n-1)/bits M)≤2*t := by
  refine ⟨Files.easy_inP,fun M decides n pos => quadratic M n pos (fun a b => ?_)⟩
  simpa only [Files.easy_file] using decides (file a b)

/-- On arbitrarily large raw files, the very first valid rejection needs
more than any prescribed multiple of the time light needs to cross the file. -/
theorem past_linear (M : Machine)
    (decides : ∀x,∃t,(M.run (M.initial x []) t).control=.halt (HistoryCNF.binarySATLanguage x))
    (multiple minimumLength : ℕ) :
    ∃ (n : ℕ) (a : Payload n), minimumLength<(file a a).length ∧
      ∀t,(M.run (M.initial (file a a) []) t).control=.halt false → multiple*(file a a).length<t := by
  let m := 32*(multiple+1)
  let n := bits M*m+minimumLength+12
  have pos : 0<n := by dsimp [n]; omega
  have large : 11≤n := by dsimp [n]; omega
  have statePos : 0<bits M := Nat.size_pos.mpr (Fintype.card_pos (α:=Option (Control M.extraStates)))
  have blocks : m≤(n-1)/bits M := (Nat.le_div_iff_mul_le statePos).mpr (by dsimp [n]; rw [Nat.mul_comm m]; omega)
  obtain ⟨a,bound⟩ := raw_sat M decides n pos
  refine ⟨n,a,by rw [Files.file_length]; dsimp [n]; omega,?_⟩
  intro t halt
  have paid := (Nat.mul_le_mul_left n blocks).trans (bound t halt)
  have far : 2*(multiple*(8*n+11)) < n*m := calc
    _ ≤ 2*(multiple*(9*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = n*(18*multiple) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by dsimp [m]; omega) pos
  rw [Files.file_length]
  omega

end PhysicalPnp.FixedSearch.Crossing
