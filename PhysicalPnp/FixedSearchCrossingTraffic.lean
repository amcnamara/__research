import PhysicalPnp.FixedSearchCrossingSynopsis

/-! Preparation may have a different binary transcript at each spatial cut.
All cuts describe one common prepared tape configuration for each pair of
names. The sum of transcript widths counts bit-distance across the selected
cuts. A transmitted bit crossing two cuts is charged at both. Any distinction
revealed by timing, silence or the sender's identity has to be included in
the label if it affects splicing. -/
namespace PhysicalPnp.FixedSearch.Crossing.Traffic

open Files (Payload)
open private short_count at_cut from PhysicalPnp.FixedSearchCrossingSynopsis
open private budget from PhysicalPnp.FixedSearchCrossingBound

/-- Widths are fixed for the preparation and cut, independently of the
actual payload. Labels can be different encodings of correlated information. -/
structure Profile (M : Machine) (n : ℕ) where
  start : Payload n → Payload n → M.Config
  cuts : Finset ℤ
  width : ℤ → ℕ
  label : (k : ℤ) → Payload n → Payload (width k)
  localAt : ∀k∈cuts,Synopsis.LocalAt M start (label k) k

def radius (M : Machine) (n h : ℕ) := (n-h-1)/bits M

def preparation (P : Profile M n) := ∑k∈P.cuts,P.width k

private theorem cardinal (n : ℕ) : Fintype.card (Payload n)=2^n := by
  simp [Payload,Fintype.card_fun]

/-- Sum the sizes of the crossing-record tails. Each input contributes at
most as many unit layers as the length of its own actual record. -/
private theorem layers {A : Type} [Fintype A] (length : A→ℕ) (r : ℕ) :
    (∑j∈Finset.range r,(Finset.univ.filter fun a=>j<length a).card) ≤ ∑a,length a := by
  classical
  calc
    _ = ∑j∈Finset.range r,∑a,if j<length a then 1 else 0 := by simp only [Finset.sum_boole,Nat.cast_id]
    _ = ∑a,∑j∈Finset.range r,if j<length a then 1 else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.sum_boole,Nat.cast_id]
      exact (Finset.card_le_card (t:=Finset.range (length a))
        (fun _ h=>Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range _)

/-- At level j, at most 2^h A^(j+1) labels and padded records can explain
a diagonal that crosses no more than j times. Integrating these lower tails
costs only the post-preparation head steps, for arbitrary chosen cutoffs. -/
theorem integral (P : Profile M n) (time : Payload n→ℕ)
    (no : ∀a,(M.run (P.start a a) (time a)).control=.halt false)
    (yes : ∀a b,a≠b → ∃t,(M.run (P.start a b) t).control=.halt true) (cutoff : ℤ→ℕ) :
    (∑k∈P.cuts,∑j∈Finset.range (cutoff k), (2^n-2^(P.width k)*(alphabet M)^(j+1))) ≤ ∑a,time a := by
  let trace (k : ℤ) (a : Payload n) := record M k (P.start a a) (time a)
  have tail (k : ℤ) (hk : k∈P.cuts) (j : ℕ) :
      2^n-2^(P.width k)*(alphabet M)^(j+1) ≤
        (Finset.univ.filter fun a=>(j<(trace k a).length)).card := by
    have short := short_count (P.label k) (trace k)
      (at_cut M P.start (P.label k) k (P.localAt k hk) time no yes) (j+1)
    have partition := Finset.filter_card_add_filter_neg_card_eq_card
      (s:=Finset.univ) (fun a : Payload n=>(trace k a).length<j+1)
    simp only [not_lt,Nat.succ_le_iff,Finset.card_univ,cardinal] at partition
    change _ ≤ 2^(P.width k)*(alphabet M)^(j+1) at short
    omega
  calc
    _ ≤ ∑k∈P.cuts,∑a,(trace k a).length := Finset.sum_le_sum (fun k hk=>
      (Finset.sum_le_sum (fun j _=>tail k hk j)).trans (layers _ _))
    _ = ∑a,∑k∈P.cuts,(trace k a).length := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun a _=>total_crossings M _ _ _)

private theorem half (M : Machine) (n h j : ℕ) (below : j<radius M n h) :
    2^n ≤ 2*(2^n - 2^h*(alphabet M)^(j+1)) := by
  have small : h<n := by
    by_contra! wide
    simp [radius,Nat.sub_eq_zero_of_le wide] at below
  have full : 2*(2^h*(alphabet M)^(radius M n h))≤2^n := calc
    _ = 2^h*(2*(alphabet M)^(radius M n h)) := by ring
    _ ≤ 2^h*2^(n-h) := Nat.mul_le_mul_left _ (budget M (n-h) (by omega))
    _ = _ := by rw [←pow_add,show h+(n-h)=n by omega]
  have alphabet_pos : 0<alphabet M := Fintype.card_pos (α:=Option (Control M.extraStates))
  have smaller := Nat.mul_le_mul_left (2^h)
    (Nat.pow_le_pow_right alphabet_pos (show j+1≤radius M n h by omega))
  omega

theorem total_time (P : Profile M n) (time : Payload n→ℕ)
    (no : ∀a,(M.run (P.start a a) (time a)).control=.halt false)
    (yes : ∀a b,a≠b → ∃t,(M.run (P.start a b) t).control=.halt true) :
    2^n*(∑k∈P.cuts,radius M n (P.width k)) ≤ 2*∑a,time a := by
  let r (k : ℤ) := radius M n (P.width k)
  calc
    _ = ∑k∈P.cuts,∑_j∈Finset.range (r k), 2^n := by simp [r,Finset.mul_sum,Nat.mul_comm]
    _ ≤ ∑k∈P.cuts,∑j∈Finset.range (r k), 2*(2^n-2^(P.width k)*(alphabet M)^(j+1)) :=
      Finset.sum_le_sum (fun k _=>Finset.sum_le_sum (fun j hj=>half M n _ j (Finset.mem_range.mp hj)))
    _ = 2*(∑k∈P.cuts,∑j∈Finset.range (r k), (2^n-2^(P.width k)*(alphabet M)^(j+1))) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left 2 (integral P time no yes r)

private theorem local_value (M : Machine) (n h : ℕ) : n≤h+bits M+bits M*radius M n h := by
  have pos : 0<bits M := Nat.size_pos.mpr (Fintype.card_pos (α:=Option (Control M.extraStates)))
  have div := Nat.mod_add_div (n-h-1) (bits M)
  have rem := Nat.mod_lt (n-h-1) pos
  unfold radius
  omega

private theorem account (P : Profile M n) :
    n*P.cuts.card ≤ preparation P + bits M*P.cuts.card + bits M*∑k∈P.cuts,radius M n (P.width k) := calc
  _ = ∑_k∈P.cuts,n := by simp [Nat.mul_comm]
  _ ≤ ∑k∈P.cuts,(P.width k+bits M + bits M*radius M n (P.width k)) :=
    Finset.sum_le_sum (fun k _=>local_value M n (P.width k))
  _ = _ := by simp [preparation,Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_comm]

/-- The uniform-average amortized tradeoff with no division or rounding
of the elapsed time. Cutting an overlong label never makes a negative charge. -/
theorem additive_total (P : Profile M n) (time : Payload n→ℕ)
    (no : ∀a,(M.run (P.start a a) (time a)).control=.halt false)
    (yes : ∀a b,a≠b → ∃t,(M.run (P.start a b) t).control=.halt true) :
    2^n*(n*P.cuts.card) ≤ 2^n*(preparation P + bits M*P.cuts.card) + 2*bits M*∑a,time a := by
  calc
    _ ≤ 2^n*(preparation P + bits M*P.cuts.card + bits M*∑k∈P.cuts,radius M n (P.width k)) :=
      Nat.mul_le_mul_left _ (account P)
    _ = 2^n*(preparation P + bits M*P.cuts.card) + bits M*(2^n*∑k∈P.cuts,radius M n (P.width k)) := by ring
    _ ≤ _ := by
      apply Nat.add_le_add_left
      have paid := Nat.mul_le_mul_left (bits M) (total_time P time no yes)
      simpa only [←Nat.mul_assoc,Nat.mul_comm (bits M) 2] using paid

theorem worst_case (P : Profile M n)
    (works : ∀a b,∃t,(M.run (P.start a b) t).control=.halt (decide (a≠b))) :
    ∃a,∀t,(M.run (P.start a a) t).control=.halt false →
      n*P.cuts.card ≤ preparation P + bits M*P.cuts.card + 2*bits M*t := by
  classical
  have no (a : Payload n) : ∃t,(M.run (P.start a a) t).control=.halt false := by simpa using works a a
  let time (a : Payload n) := Nat.find (no a)
  obtain ⟨a,_,maximum⟩ := Finset.exists_max_image Finset.univ time Finset.univ_nonempty
  have ceiling : (∑v,time v)≤2^n*time a := calc
    _ ≤ ∑_v : Payload n,time a := Finset.sum_le_sum (fun v hv=>maximum v hv)
    _ = _ := by simp [cardinal]
  have all := additive_total P time (fun a=>Nat.find_spec (no a))
    (fun a b ne=>by simpa [ne] using works a b)
  refine ⟨a,fun t halt=>?_⟩
  have bound := ceiling.trans (Nat.mul_le_mul_left (2^n) (Nat.find_min' (no a) halt))
  apply Nat.le_of_mul_le_mul_left (c:=2^n) _ (Nat.pow_pos (by decide : 0<2))
  calc
    _ ≤ _ := all
    _ ≤ 2^n*(preparation P+bits M*P.cuts.card) + 2*bits M*(2^n*t) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _
    _ = _ := by ring

/-- On the canonical files of length 8n+11 there are n spatial cuts
between the names. All transcripts concern the same public raw-word loader. -/
theorem raw_sat (M : Machine) (prepare : Word→M.Config)
    (decides : ∀x,∃t,(M.run (prepare x) t).control=.halt (HistoryCNF.binarySATLanguage x))
    (n : ℕ) (h : ℤ→ℕ) (label : (k : ℤ) → Payload n → Payload (h k))
    (locality : ∀k∈Files.cuts n,Synopsis.LocalAt M (fun a b=>prepare (Files.file a b)) (label k) k) :
    ∃a : Payload n,∀t,(M.run (prepare (Files.file a a)) t).control=.halt false →
      n*n ≤ (∑k∈Files.cuts n,h k) + bits M*n + 2*bits M*t := by
  let P : Profile M n := ⟨fun a b=>prepare (Files.file a b),Files.cuts n,h,label,locality⟩
  have control (a b : Payload n) : ∃t,(M.run (P.start a b) t).control=.halt (decide (a≠b)) := by
    simpa only [P,Files.sat] using decides (Files.file a b)
  simpa only [P,preparation,Files.cut_count] using worst_case P control

end PhysicalPnp.FixedSearch.Crossing.Traffic
