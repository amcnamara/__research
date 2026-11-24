import PhysicalPnp.FixedSearchCrossingBound

/-! A one-head transport bound with input-dependent preparation. A label
of h bits may be installed before time starts. For diagonal files with
the same label the two local preparations must still splice into the
mixed file. The tape on either side may already contain arbitrary data.
This condition accounts for which information crossed the cut for free. -/
namespace PhysicalPnp.FixedSearch.Crossing.Synopsis

open Files (Payload)
open private budget from PhysicalPnp.FixedSearchCrossingBound

/-- The head starts on the same side on both diagonal runs. For a pair
sharing a label, joining their local data produces the specified mixed
initialization. This allows both sides to perform their own preprocessing. -/
def LocalAt (M : Machine) (start : Payload n → Payload n → M.Config)
    (label : Payload n → Payload h) (k : ℤ) : Prop :=
  ∀ a b, label a=label b →
    side k (start a a).pos=side k (start b b).pos ∧
    splice M k (side k (start a a).pos) (start a a) (start b b)=start a b

/-- A short record together with its freely supplied label has a finite
capacity. Short records are padded with a separate unused-slot symbol. -/
private theorem short_count {C : Type} [Fintype C] (label : Payload n → Payload h)
    (f : Payload n → List C) (one : Function.Injective (fun a=>(label a,f a))) (r : ℕ) :
    (Finset.univ.filter (fun a=>(f a).length<r)).card≤2^h*(Fintype.card (Option C))^r := by
  let short := Finset.univ.filter (fun a=>(f a).length<r)
  let pack (a : ↥short) : Payload h × (Fin r → Option C) := (label a.val,fun j=>(f a.val)[j.val]?)
  have inj : Function.Injective pack := by
    intro a b eq
    apply Subtype.ext
    apply one
    have labels : label a.val=label b.val := congrArg (fun v : Payload h × (Fin r → Option C)=>v.1) eq
    change (label a.val,f a.val)=(label b.val,f b.val)
    refine Prod.ext labels ?_
    change f a.val=f b.val
    apply List.ext_getElem?
    intro i
    by_cases used : i<r
    · exact congrFun (congrArg Prod.snd eq) ⟨i,used⟩
    · have ha := (Finset.mem_filter.mp a.property).2
      have hb := (Finset.mem_filter.mp b.property).2
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  simpa only [Payload,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    using Fintype.card_le_of_injective pack inj

private theorem at_cut (M : Machine) (start : Payload n → Payload n → M.Config)
    (label : Payload n → Payload h) (k : ℤ) (locality : LocalAt M start label k)
    (time : Payload n → ℕ) (no : ∀ a,(M.run (start a a) (time a)).control=.halt false)
    (yes : ∀ a b,a≠b → ∃t,(M.run (start a b) t).control=.halt true) :
    Function.Injective (fun a=>(label a,record M k (start a a) (time a))) := by
  intro a b same
  by_contra ne
  obtain ⟨loc,mixed⟩ := locality a b (congrArg Prod.fst same)
  obtain ⟨t,neg⟩ := splice_halts M k _ _ _ _ false loc (no a) (no b) (congrArg Prod.snd same)
  rw [mixed] at neg
  obtain ⟨u,pos⟩ := yes a b ne
  exact Bool.false_ne_true (M.halt_unique _ neg pos)

/-- Uniformly over the diagonal payloads, the head pays the crossing
cost on every cut after deducting the capacity of a free h-bit label. -/
theorem total_time (M : Machine) (start : Payload n → Payload n → M.Config)
    (label : Payload n → Payload h) (cuts : Finset ℤ) (locality : ∀k∈cuts,LocalAt M start label k)
    (time : Payload n → ℕ) (no : ∀ a,(M.run (start a a) (time a)).control=.halt false)
    (yes : ∀ a b,a≠b → ∃t,(M.run (start a b) t).control=.halt true)
    (r : ℕ) (few : 2*(2^h*(alphabet M)^r)≤2^n) :
    2^n*(cuts.card*r)≤2*∑ a,time a := by
  let trace k (a : Payload n) := record M k (start a a) (time a)
  have cards : Fintype.card (Payload n)=2^n := by simp [Payload,Fintype.card_fun]
  have lower (k : ℤ) (hk : k∈cuts) : 2^n*r≤2*∑a,(trace k a).length := by
    let short := Finset.univ.filter fun a=>(trace k a).length<r
    let long := Finset.univ \ short
    have small : short.card ≤ 2^h*(alphabet M)^r :=
      short_count label (trace k) (at_cut M start label k (locality k hk) time no yes) r
    have all : long.card+short.card=2^n := (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ short)).trans cards
    have half : 2^n≤2*long.card := by omega
    have mass : long.card*r≤∑a,(trace k a).length := calc
      _ = ∑ _a ∈ long,r := by simp
      _ ≤ ∑ a ∈ long,(trace k a).length := Finset.sum_le_sum (fun a ha => by
        have missing := (Finset.mem_sdiff.mp ha).2
        exact Nat.le_of_not_gt (fun lt=>missing (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)))
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ long)
    exact (Nat.mul_le_mul_right r half).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 mass)
  calc
    _ = ∑ _k ∈ cuts,2^n*r := by simp; ring
    _ ≤ ∑ k ∈ cuts,2*∑ a,(trace k a).length := Finset.sum_le_sum lower
    _ = 2*∑ a,∑ k ∈ cuts,(trace k a).length := by rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun a _=>total_crossings M _ _ _)

/-- For h<n, some diagonal pays this lower bound at every halting time.
The label and initial local tapes may depend on the length. -/
theorem worst_case (M : Machine) (start : Payload n → Payload n → M.Config)
    (label : Payload n → Payload h) (cuts : Finset ℤ) (locality : ∀k∈cuts,LocalAt M start label k)
    (shorter : h<n)
    (works : ∀a b, ∃t,(M.run (start a b) t).control=.halt (decide (a≠b))) :
    ∃a, ∀t,(M.run (start a a) t).control=.halt false →
      cuts.card*((n-h-1)/bits M)≤2*t := by
  classical
  let r := (n-h-1)/bits M
  have no (a : Payload n) : ∃t,(M.run (start a a) t).control=.halt false := by simpa using works a a
  let time (a : Payload n) := Nat.find (no a)
  have possible : 2*(2^h*(alphabet M)^r)≤2^n := calc
    _ = 2^h*(2*(alphabet M)^r) := by ring
    _ ≤ 2^h*2^(n-h) := Nat.mul_le_mul_left _ (budget M (n-h) (by omega))
    _ = 2^n := by rw [←pow_add,show h+(n-h)=n by omega]
  have sum := total_time M start label cuts locality time (fun a=>Nat.find_spec (no a))
    (fun a b ne=>by simpa [ne] using works a b) r possible
  obtain ⟨a,_,maximum⟩ := Finset.exists_max_image Finset.univ time Finset.univ_nonempty
  have ceiling : (∑v,time v)≤2^n*time a := calc
    _ ≤ ∑ _v : Payload n,time a := Finset.sum_le_sum fun v hv=>maximum v hv
    _ = _ := by simp [Payload,Fintype.card_fun]
  have bound : cuts.card*r≤2*time a := by
    apply Nat.le_of_mul_le_mul_left (c:=2^n) _ (Nat.pow_pos (by decide : 0<2))
    simpa only [Nat.mul_left_comm] using sum.trans (Nat.mul_le_mul_left 2 ceiling)
  exact ⟨a,fun t halt=>bound.trans (Nat.mul_le_mul_left 2 (Nat.find_min' (no a) halt))⟩

end PhysicalPnp.FixedSearch.Crossing.Synopsis
