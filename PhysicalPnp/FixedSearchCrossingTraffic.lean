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

/-- Reserved transcript capacity summed over spatial cuts, in bit-distance
units. Actual variable-length communication needs an encoding of its history. -/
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

/-- The outer Option distinguishes unused positions beyond the chosen cut
level. The inner Option pads an already-ended crossing record up to it. -/
private def slot (xs : List C) (level i : ℕ) : Option (Option C) :=
  if i<level then some xs[i]? else none

private theorem level_of_slot (xs : List C) (level i : ℕ) :
    (slot xs level i).isSome = decide (i<level) := by
  by_cases h : i<level <;> simp [slot,h]

private theorem data_of_slot (xs : List C) (level i : ℕ) (room : xs.length≤level) :
    (slot xs level i).join = xs[i]? := by
  by_cases h : i<level
  · simp [slot,h]
  · simp [slot,h,List.getElem?_eq_none (by omega : xs.length≤i)]

/-- An input with record length l receives a ticket for every integer level
between l and r. The public label and r symbols with two distinct padding
values recover both the actual input and which ticket was selected. -/
private theorem shortfall {A C : Type} [Fintype A] [Fintype C] (f : A→List C) (label : A→Payload h)
    (inj : Function.Injective (fun a=>(label a,f a))) (r : ℕ) :
    (∑a : A,(r+1-(f a).length)) ≤ 2^h*(Fintype.card (Option (Option C)))^r := by
  classical
  let Ticket := (a : A) × Fin (r+1-(f a).length)
  let level (p : Ticket) := (f p.1).length + p.2.val
  have room (p : Ticket) : (f p.1).length≤level p := Nat.le_add_right ..
  have capacity (p : Ticket) : level p≤r := by
    have below := p.2.isLt
    dsimp [level]
    omega
  let pack (p : Ticket) : Payload h × (Fin r→Option (Option C)) :=
    (label p.1,fun j=>slot (f p.1) (level p) j.val)
  have injective : Function.Injective pack := by
    intro p q same
    have atIndex (i : Fin r) : slot (f p.1) (level p) i.val = slot (f q.1) (level q) i.val :=
      congrFun (congrArg Prod.snd same) i
    have mask (i : Fin r) : i.val < level p ↔ i.val < level q := by
      have eq := congrArg Option.isSome (atIndex i)
      simpa only [level_of_slot,decide_eq_true_eq] using Bool.eq_iff_iff.mp eq
    have left (i j : ℕ) (upper : i≤r) (take : ∀k : Fin r,k.val < i → k.val < j) : i≤j := by
      by_contra! smaller
      exact Nat.lt_irrefl j (take ⟨j,by omega⟩ smaller)
    have equal := le_antisymm (left _ _ (capacity p) (fun i=>(mask i).mp))
      (left _ _ (capacity q) (fun i=>(mask i).mpr))
    have data : f p.1=f q.1 := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i<r
      · simpa only [data_of_slot _ _ _ (room p),data_of_slot _ _ _ (room q)] using
          congrArg Option.join (atIndex ⟨i,hi⟩)
      · rw [List.getElem?_eq_none (le_trans (room p) (by have := capacity p; omega)),
          List.getElem?_eq_none (le_trans (room q) (by have := capacity q; omega))]
    have labels : label p.1=label q.1 :=
      congrArg (fun v : Payload h × (Fin r→Option (Option C))=>v.1) same
    have name : p.1=q.1 := inj (Prod.ext labels data)
    obtain ⟨a,u⟩ := p
    obtain ⟨b,v⟩ := q
    change a=b at name
    subst b
    change (f a).length+u.val=(f a).length+v.val at equal
    have eq : u=v := Fin.ext (by omega)
    cases eq
    rfl
  simpa only [Ticket,Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Payload] using Fintype.card_le_of_injective pack injective

private theorem remainder_credit (s b : ℕ) (lt : s<b) : b≤(b-s)*2^s := calc
  _ = (b-s)+s := by omega
  _ ≤ (b-s)+(b-s)*s := Nat.add_le_add_left (by
    have h := Nat.mul_le_mul_right s (show 1≤b-s by omega)
    simpa only [Nat.one_mul] using h) _
  _ = (b-s)*(s+1) := by ring
  _ ≤ _ := Nat.mul_le_mul_left _ (show s+1≤2^s from Nat.lt_two_pow_self)

/-- For a power-of-two uniform payload, the two pad symbols fit in the
repository's existing head-bit width. The preparation plus expected head
record then carries all n payload bits, with no rounding surcharge. -/
theorem expected_bits {C : Type} [Fintype C] (b : ℕ) (positive : 0<b)
    (alphabet_fits : Fintype.card (Option (Option C))≤2^b)
    (f : Payload n→List C) (label : Payload n→Payload h)
    (inj : Function.Injective (fun a=>(label a,f a))) :
    2^n*n ≤ 2^n*h + b*∑a,(f a).length := by
  by_cases small : n≤h
  · exact (Nat.mul_le_mul_left _ small).trans (Nat.le_add_right ..)
  let r := (n-h)/b
  let s := (n-h)%b
  let Q := 2^(h+b*r)
  let N := 2^n
  let L := ∑a,(f a).length
  have residue : s<b := Nat.mod_lt _ positive
  have split : n=h+b*r+s := by
    have rem := Nat.mod_add_div (n-h) b
    dsimp only [r,s]
    omega
  have power : N=Q*2^s := by dsimp [N,Q]; rw [←pow_add,←split]
  have tails : (∑a : Payload n,(r+1-(f a).length)) ≤ Q := calc
    _ ≤ _ := shortfall f label inj r
    _ ≤ 2^h*(2^b)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left alphabet_fits r)
    _ = _ := by dsimp [Q]; rw [←pow_mul,←pow_add]
  have counted : N*(r+1)≤L+Q := calc
    _ = ∑_a : Payload n,(r+1) := by simp [N,cardinal]
    _ ≤ ∑a : Payload n,((f a).length+(r+1-(f a).length)) := Finset.sum_le_sum (fun a _=>by omega)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add_left tails _
  have overhead : b*Q≤N*(b-s) := calc
    _ ≤ ((b-s)*2^s)*Q := Nat.mul_le_mul_right _ (remainder_credit s b residue)
    _ = _ := by rw [power]; ring
  have restored : b*r+s+(b-s)=b*(r+1) := by rw [Nat.add_assoc,Nat.add_sub_of_le residue.le]; ring
  have fixed : N*(b*r+s)+(N*(b-s))≤b*L+(N*(b-s)) := calc
    _ = b*(N*(r+1)) := by rw [←Nat.mul_add,restored]; ring
    _ ≤ b*(L+Q) := Nat.mul_le_mul_left b counted
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_left overhead _
  have encoded := Nat.le_of_add_le_add_right fixed
  change N*n ≤ N*h+b*L
  calc
    _ = N*(h+b*r+s) := congrArg (fun j=>N*j) split
    _ = N*h+N*(b*r+s) := by ring
    _ ≤ _ := Nat.add_le_add_left encoded _

/-- Uniform preparation bit-distance plus head bit-distance pays the full
payload at every cut. This sharpens the threshold bound by charging all
short-record levels together, including levels with a partial final bit group. -/
theorem exact_total (P : Profile M n) (time : Payload n→ℕ)
    (no : ∀a,(M.run (P.start a a) (time a)).control=.halt false)
    (yes : ∀a b,a≠b → ∃t,(M.run (P.start a b) t).control=.halt true) :
    2^n*(n*P.cuts.card) ≤ 2^n*preparation P + bits M*∑a,time a := by
  let trace (k : ℤ) (a : Payload n) := record M k (P.start a a) (time a)
  have positive : 0<bits M := Nat.size_pos.mpr (Fintype.card_pos (α:=Option (Control M.extraStates)))
  have room : Fintype.card (Option (Option (Control M.extraStates)))≤2^(bits M) := by
    rw [Fintype.card_option]
    exact Nat.lt_size_self (alphabet M)
  calc
    _ = ∑_k∈P.cuts, 2^n*n := by simp; ring
    _ ≤ ∑k∈P.cuts,(2^n*P.width k+bits M*∑a,(trace k a).length) := Finset.sum_le_sum (fun k hk=>
      expected_bits (bits M) positive room (trace k) (P.label k) (at_cut M P.start (P.label k) k (P.localAt k hk) time no yes))
    _ = 2^n*preparation P+bits M*∑a,∑k∈P.cuts,(trace k a).length := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_comm (s:=P.cuts) (t:=Finset.univ)]
      rfl
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun a _=>total_crossings M _ _ _))) _

theorem exact_worst (P : Profile M n)
    (works : ∀a b,∃t,(M.run (P.start a b) t).control=.halt (decide (a≠b))) :
    ∃a,∀t,(M.run (P.start a a) t).control=.halt false →
      n*P.cuts.card ≤ preparation P + bits M*t := by
  classical
  have no (a : Payload n) : ∃t,(M.run (P.start a a) t).control=.halt false := by simpa using works a a
  let time (a : Payload n) := Nat.find (no a)
  obtain ⟨a,_,maximum⟩ := Finset.exists_max_image Finset.univ time Finset.univ_nonempty
  have ceiling : (∑v,time v)≤2^n*time a := calc
    _ ≤ ∑_v : Payload n,time a := Finset.sum_le_sum (fun v hv=>maximum v hv)
    _ = _ := by simp [cardinal]
  have all := exact_total P time (fun a=>Nat.find_spec (no a))
    (fun a b ne=>by simpa [ne] using works a b)
  refine ⟨a,fun t halt=>?_⟩
  have bound := ceiling.trans (Nat.mul_le_mul_left (2^n) (Nat.find_min' (no a) halt))
  apply Nat.le_of_mul_le_mul_left (c:=2^n) _ (Nat.pow_pos (by decide : 0<2))
  calc
    _ ≤ _ := all
    _ ≤ 2^n*preparation P + bits M*(2^n*t) := Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _
    _ = _ := by ring

theorem raw_exact (M : Machine) (prepare : Word→M.Config)
    (decides : ∀x,∃t,(M.run (prepare x) t).control=.halt (HistoryCNF.binarySATLanguage x))
    (n : ℕ) (h : ℤ→ℕ) (label : (k : ℤ) → Payload n → Payload (h k))
    (locality : ∀k∈Files.cuts n,Synopsis.LocalAt M (fun a b=>prepare (Files.file a b)) (label k) k) :
    ∃a : Payload n,∀t,(M.run (prepare (Files.file a a)) t).control=.halt false →
      n*n ≤ (∑k∈Files.cuts n,h k) + bits M*t := by
  let P : Profile M n := ⟨fun a b=>prepare (Files.file a b),Files.cuts n,h,label,locality⟩
  have control (a b : Payload n) : ∃t,(M.run (P.start a b) t).control=.halt (decide (a≠b)) := by
    simpa only [P,Files.sat] using decides (Files.file a b)
  simpa only [P,preparation,Files.cut_count] using exact_worst P control

/-- The integral threshold comparison also holds with a per-cut allowance
of one control symbol and a twofold charge to head time. -/
theorem additive_total (P : Profile M n) (time : Payload n→ℕ)
    (no : ∀a,(M.run (P.start a a) (time a)).control=.halt false)
    (yes : ∀a b,a≠b → ∃t,(M.run (P.start a b) t).control=.halt true) :
    2^n*(n*P.cuts.card) ≤ 2^n*(preparation P + bits M*P.cuts.card) + 2*bits M*∑a,time a :=
  (exact_total P time no yes).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) (Nat.mul_le_mul_right _ (by omega)))

private theorem allowance (h b D t : ℕ) : h+b*t≤h+b*D+2*b*t :=
  Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul_right _ (by omega))

theorem worst_case (P : Profile M n)
    (works : ∀a b,∃t,(M.run (P.start a b) t).control=.halt (decide (a≠b))) :
    ∃a,∀t,(M.run (P.start a a) t).control=.halt false →
      n*P.cuts.card ≤ preparation P + bits M*P.cuts.card + 2*bits M*t := by
  obtain ⟨a,pays⟩ := exact_worst P works
  exact ⟨a,fun t halt=>(pays t halt).trans (allowance ..)⟩

theorem raw_sat (M : Machine) (prepare : Word→M.Config)
    (decides : ∀x,∃t,(M.run (prepare x) t).control=.halt (HistoryCNF.binarySATLanguage x))
    (n : ℕ) (h : ℤ→ℕ) (label : (k : ℤ) → Payload n → Payload (h k))
    (locality : ∀k∈Files.cuts n,Synopsis.LocalAt M (fun a b=>prepare (Files.file a b)) (label k) k) :
    ∃a : Payload n,∀t,(M.run (prepare (Files.file a a)) t).control=.halt false →
      n*n ≤ (∑k∈Files.cuts n,h k) + bits M*n + 2*bits M*t := by
  obtain ⟨a,pays⟩ := raw_exact M prepare decides n h label locality
  exact ⟨a,fun t halt=>(pays t halt).trans (allowance ..)⟩

end PhysicalPnp.FixedSearch.Crossing.Traffic
