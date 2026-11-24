import PhysicalPnp.FixedSearchPositiveFiles
import PhysicalPnp.FixedSearchCrossingBound

/-! An average and a worst-case lower bound on genuinely satisfiable raw
inputs of every length in the signed-unit family. All comparisons charge
actual transitions of the native one-head machine. -/
namespace PhysicalPnp.FixedSearch.Positive

open Crossing (record splice splice_halts total_crossings alphabet bits)
open Crossing.Files (Payload)
open private charged budget payload_card from PhysicalPnp.FixedSearchCrossingBound

private theorem join (M : Machine) (n : ℕ) (pos : 0<n) (a b : Payload n) (k : ℤ) (hk : k∈cuts n) :
    splice M k (Crossing.side k 0) (M.initial (file a a) []) (M.initial (file b b) [])=M.initial (file a b) [] := by
  have gap := (Finset.mem_Ico.mp hk).1
  have u : 0<unitWidth n := by dsimp [unitWidth]; omega
  have west : Crossing.side k 0=false := decide_eq_false (by omega)
  simp only [west,splice,Machine.initial,Machine.Config.mk.injEq,true_and]
  funext i
  by_cases h : i<k
  · simp only [Crossing.side,not_le.mpr h,decide_false,if_true,before a b k hk i h]
  · have hi := not_lt.mp h
    simp only [Crossing.side,hi,decide_true,Bool.true_eq_false,if_false,after a b k hk i hi]

/-- Different satisfiable runs must cross each padding boundary with
separate transcripts. Splicing equal transcripts would actually accept a
contradictory pair of assignments. -/
theorem distinct (M : Machine) (n : ℕ) (pos : 0<n) (elapsed : Payload n→ℕ)
    (yes : ∀a,(M.run (M.initial (file a a) []) (elapsed a)).control=.halt true)
    (no : ∀a b : Payload n,a≠b → ∃t,(M.run (M.initial (file a b) []) t).control=.halt false)
    (k : ℤ) (hk : k∈cuts n) : Function.Injective (fun a => record M k (M.initial (file a a) []) (elapsed a)) := by
  intro a b eq
  by_contra ne
  obtain ⟨v,reject⟩ := no a b ne
  obtain ⟨u,accept⟩ := splice_halts M k (M.initial (file a a) []) (M.initial (file b b) [])
    (elapsed a) (elapsed b) true rfl (yes a) (yes b) eq
  change (M.run (splice M k (Crossing.side k 0) (M.initial (file a a) []) (M.initial (file b b) [])) u).control=_ at accept
  rw [join M n pos a b k hk] at accept
  exact Bool.false_ne_true (M.halt_unique _ reject accept)

theorem total_time (M : Machine) (n r : ℕ) (pos : 0<n) (elapsed : Payload n→ℕ)
    (yes : ∀a,(M.run (M.initial (file a a) []) (elapsed a)).control=.halt true)
    (no : ∀a b : Payload n,a≠b → ∃t,(M.run (M.initial (file a b) []) t).control=.halt false)
    (few : 2*(alphabet M)^r≤2^n) : 2^n*(gapWidth n*r)≤2*∑a,elapsed a := by
  let trace k (a : Payload n) := record M k (M.initial (file a a) []) (elapsed a)
  have atCut (k : ℤ) (hk : k∈cuts n) : 2^n*r≤2*∑a,(trace k a).length := by
    rw [←payload_card]
    apply charged (trace k) (distinct M n pos elapsed yes no k hk)
    simpa only [payload_card] using few
  calc
    _ = ∑ _k ∈ cuts n,2^n*r := by simp [cut_count]; ring
    _ ≤ ∑ k ∈ cuts n,2*∑a,(trace k a).length := Finset.sum_le_sum atCut
    _ = 2*∑a,∑k ∈ cuts n,(trace k a).length := by rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun _ _ => total_crossings M _ _ _))

/-- For some positive instance, even the first acceptance requires this
many steps. This quantifies over arbitrary implementations of the promise. -/
theorem slow_yes (M : Machine) (n : ℕ) (pos : 0<n)
    (decides : ∀a b : Payload n,∃t,(M.run (M.initial (file a b) []) t).control=.halt (decide (a=b))) :
    ∃a : Payload n, ∀t,(M.run (M.initial (file a a) []) t).control=.halt true →
      gapWidth n*((n-1)/bits M)≤2*t := by
  classical
  have yes (a : Payload n) : ∃t,(M.run (M.initial (file a a) []) t).control=.halt true := by simpa using decides a a
  have no (a b : Payload n) (ne : a≠b) : ∃t,(M.run (M.initial (file a b) []) t).control=.halt false := by
    simpa [ne] using decides a b
  let elapsed (a : Payload n) := Nat.find (yes a)
  let r := (n-1)/bits M
  have sum := total_time M n r pos elapsed (fun a => Nat.find_spec (yes a)) no (budget M n pos)
  obtain ⟨a,_,maximum⟩ := Finset.exists_max_image Finset.univ elapsed Finset.univ_nonempty
  have ceiling : (∑v,elapsed v)≤2^n*elapsed a := calc
    _ ≤ ∑ _v : Payload n,elapsed a := Finset.sum_le_sum (fun v hv => maximum v hv)
    _ = _ := by simp [payload_card]
  have combined := sum.trans (Nat.mul_le_mul_left 2 ceiling)
  have bound : gapWidth n*r≤2*elapsed a := by
    apply Nat.le_of_mul_le_mul_left (c:=2^n) _ (Nat.pow_pos (by decide : 0<2))
    simpa only [Nat.mul_left_comm] using combined
  exact ⟨a,fun t ht => bound.trans (Nat.mul_le_mul_left _ (Nat.find_min' (yes a) ht))⟩

private theorem bit_pos (M : Machine) : 0<bits M := Nat.size_pos.mpr (Fintype.card_pos (α:=Option (Control M.extraStates)))

/-- The near-quadratic lower is stated directly in the physical raw word
length L. Here size L is its binary digit count, and bits M is constant
for a fixed decider. Only L−1 removes the final formula terminator. -/
theorem raw_bit_cost (M : Machine) (n : ℕ) (large : bits M<n)
    (decides : ∀x,∃t,(M.run (M.initial x []) t).control=.halt (HistoryCNF.binarySATLanguage x)) :
    ∃a : Payload n, let x := file a a; let L := x.length
      HistoryCNF.binarySATLanguage x=true ∧ candidate x=List.ofFn a ∧
      ∀t,(M.run (M.initial x []) t).control=.halt true → (L-1)^2 ≤ 16*bits M*(26+12*L.size)*t := by
  have pos : 0<n := (bit_pos M).trans large
  obtain ⟨a,hard⟩ := slow_yes M n pos (fun a b => by simpa only [sat] using decides (file a b))
  let x := file a a
  let L := x.length
  let b := bits M
  let r := (n-1)/b
  have bpos : 0<b := bit_pos M
  have bSmall : b<n := large
  have fileSize : L=length n+1 := file_length a a
  have raw : L-1=length n := by omega
  have nSmall : n≤L := by dsimp [length] at fileSize; omega
  have rPos : 1≤r := (Nat.le_div_iff_mul_le bpos).mpr (by omega)
  have quotient : n ≤ b*(r+1) := by
    have eq := Nat.mod_add_div (n-1) b
    have small := Nat.mod_lt (n-1) bpos
    rw [Nat.mul_add,Nat.mul_one]
    change n≤b*((n-1)/b)+b
    omega
  have nBound : n≤(2*b)*r := calc
    _ ≤ b*(r+1) := quotient
    _ ≤ b*(2*r) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have costSize : length n≤n*(26+12*L.size) := (bounds n).1.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.size_le_size nSmall)) _))
  refine ⟨a,by simp [sat],candidate_eq a a,?_⟩
  intro t halt
  have paid := hard t halt
  have traffic : gapWidth n*n≤4*b*t := calc
    _ ≤ gapWidth n*((2*b)*r) := Nat.mul_le_mul_left _ nBound
    _ = 2*b*(gapWidth n*r) := by ring
    _ ≤ 2*b*(2*t) := Nat.mul_le_mul_left _ paid
    _ = _ := by ring
  change (L-1)^2≤16*b*(26+12*L.size)*t
  rw [raw,pow_two]
  calc
    _ ≤ (4*gapWidth n)*(n*(26+12*L.size)) := Nat.mul_le_mul (bounds n).2 costSize
    _ = 4*(26+12*L.size)*(gapWidth n*n) := by ring
    _ ≤ 4*(26+12*L.size)*(4*b*t) := Nat.mul_le_mul_left _ traffic
    _ = _ := by ring

end PhysicalPnp.FixedSearch.Positive
