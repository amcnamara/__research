import PhysicalPnp.IsingSignedPatch

/-! Numbered lists of unit signed pair interactions compiled to the square
patch lattice. Every edge gets two private vertices, including a loop or a
second copy of a previous edge. -/

namespace PhysicalPnp.IsingListPatch

open IsingPatchNetwork (Increasing Cable)
open IsingSignedPatch (edgeCost)

structure Source (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  negative : Fin m → Bool

structure Record (n : ℕ) where
  left : Fin n
  right : Fin n
  negative : Bool

def Source.record (F : Source n m) (e : Fin m) : Record n := ⟨F.left e,F.right e,F.negative e⟩
def repeated (m : ℕ) (r : Record n) : Source n m := ⟨fun _ => r.left,fun _ => r.right,fun _ => r.negative⟩
def ofList (edges : List (Record n)) : Source n edges.length :=
  ⟨fun i => (edges.get i).left,fun i => (edges.get i).right,fun i => (edges.get i).negative⟩

/-- The numbering is supplied as data, so the adapter also accepts indexed
families whose vertex and edge types carry explicit computable bijections. -/
def ofNumbering (vertices : V ≃ Fin n) (edges : E ≃ Fin m) (l r : E→V) (sign : E→Bool) : Source n m :=
  ⟨fun i => vertices (l (edges.symm i)),fun i => vertices (r (edges.symm i)),fun i => sign (edges.symm i)⟩

def sourceEnergy (F : Source n m) (s : Fin n→Bool) := ∑ e,edgeCost (F.negative e) (s (F.left e)) (s (F.right e))

theorem numbered_energy [Fintype E] (vertices : V ≃ Fin n) (edges : E ≃ Fin m) (l r : E→V) (neg : E→Bool) (s : Fin n→Bool) :
    sourceEnergy (ofNumbering vertices edges l r neg) s=∑ e : E,edgeCost (neg e) (s (vertices (l e))) (s (vertices (r e))) :=
  edges.symm.sum_comp (fun e => edgeCost (neg e) (s (vertices (l e))) (s (vertices (r e))))

def order (n m : ℕ) := n+2*m
def baseline (n m : ℕ) := 2*Fintype.card (Increasing (order n m))-3*m

def original (m : ℕ) (v : Fin n) : Fin (order n m) := ⟨v.val,by have := v.isLt; unfold order; omega⟩
def first (n : ℕ) (e : Fin m) : Fin (order n m) := ⟨n+e.val,by have := e.isLt; unfold order; omega⟩
def second (n : ℕ) (e : Fin m) : Fin (order n m) := ⟨n+m+e.val,by have := e.isLt; unfold order; omega⟩

def restrict (s : Fin (order n m)→Bool) (v : Fin n) := s (original m v)

/-- Both hidden spins copy the listed left endpoint. -/
def extend (F : Source n m) (s : Fin n→Bool) (v : Fin (order n m)) :=
  if old : v.val<n then s ⟨v.val,old⟩ else if lower : v.val<n+m then
    s (F.left ⟨v.val-n,by omega⟩) else s (F.left ⟨v.val-(n+m),by have := v.isLt; unfold order at this; omega⟩)

theorem extend_original (F : Source n m) (s : Fin n→Bool) (v : Fin n) : extend F s (original m v)=s v := by
  simp [extend,original,v.isLt]

theorem extend_first (F : Source n m) (s : Fin n→Bool) (e : Fin m) : extend F s (first n e)=s (F.left e) := by
  simp [extend,first,e.isLt]

theorem extend_second (F : Source n m) (s : Fin n→Bool) (e : Fin m) : extend F s (second n e)=s (F.left e) := by
  have stop : ¬ n+m+e.val<n := by omega
  simp [extend,second,stop]

abbrev Piece (m : ℕ) := Fin m × Fin 3

def startPair (F : Source n m) (e : Fin m) : Increasing (order n m) :=
  ⟨(original m (F.left e),first n e),by change (F.left e).val<n+e.val; have := (F.left e).isLt; omega⟩
def innerPair (n : ℕ) (e : Fin m) : Increasing (order n m) :=
  ⟨(first n e,second n e),by change n+e.val<n+m+e.val; have := e.isLt; omega⟩
def endPair (F : Source n m) (e : Fin m) : Increasing (order n m) :=
  ⟨(original m (F.right e),second n e),by change (F.right e).val<n+m+e.val; have := (F.right e).isLt; omega⟩

def pair (F : Source n m) (d : Piece m) := (![startPair F d.1,innerPair n d.1,endPair F d.1]) d.2
def preference (F : Source n m) (d : Piece m) := if d.2=2 then F.negative d.1 else false

/-- Decode the larger endpoint to recover the sole possible source edge.
The two comparisons on the smaller endpoint pick the path segment. -/
def decode (F : Source n m) (q : Increasing (order n m)) : Option (Piece m) :=
  let u := q.val.1.val
  let v := q.val.2.val
  if old : v<n then none else if low : v<n+m then
    let e : Fin m := ⟨v-n,by omega⟩
    if u=(F.left e).val then some (e,0) else none
  else
    let e : Fin m := ⟨v-(n+m),by have room : v<order n m := q.val.2.isLt; unfold order at room; omega⟩
    if u=n+e.val then some (e,1) else if u=(F.right e).val then some (e,2) else none

theorem decode_pair (F : Source n m) (d : Piece m) : decode F (pair F d)=some d := by
  rcases d with ⟨e,j⟩
  have h := e.isLt
  have top : ¬n+m+e.val<n := by omega
  have far : (F.right e).val≠n+e.val := by have := (F.right e).isLt; omega
  fin_cases j <;> simp [pair,decode,startPair,innerPair,endPair,original,first,second,h,top,far]

theorem pair_injective (F : Source n m) : Function.Injective (pair F) := by
  intro a b same
  exact Option.some.inj ((decode_pair F a).symm.trans ((congrArg (decode F) same).trans (decode_pair F b)))

private theorem pair_ext {q t : Increasing N} (one : q.val.1.val=t.val.1.val) (two : q.val.2.val=t.val.2.val) : q=t :=
  Subtype.ext (Prod.ext (Fin.ext one) (Fin.ext two))

theorem pair_of_decode (F : Source n m) {q : Increasing (order n m)} {d : Piece m} (hit : decode F q=some d) : pair F d=q := by
  unfold decode at hit
  dsimp only at hit
  split at hit
  · contradiction
  · rename_i upper
    split at hit
    · rename_i middle
      split at hit
      · rename_i equal
        cases hit
        apply pair_ext equal.symm
        change n+(q.val.2.val-n)=q.val.2.val
        omega
      · contradiction
    · rename_i high
      split at hit
      · rename_i equal
        cases hit
        apply pair_ext equal.symm
        change n+m+(q.val.2.val-(n+m))=q.val.2.val
        omega
      · split at hit
        · rename_i equal
          cases hit
          apply pair_ext equal.symm
          change n+m+(q.val.2.val-(n+m))=q.val.2.val
          omega
        · contradiction

/-- A vacant pair has two signs of each kind. An occupied pair has three
copies of its prescribed sign and one of its opposite. -/
def cableSign (F : Source n m) (e : Cable (order n m)) :=
  match decode F e.1 with
  | none => decide (e.2.val<2)
  | some d => if e.2.val<3 then preference F d else !(preference F d)

def owner (v : Fin (order n m)) : Option (Fin m) :=
  if old : v.val<n then none else if lower : v.val<n+m then some ⟨v.val-n,by omega⟩
  else some ⟨v.val-(n+m),by have := v.isLt; unfold order at this; omega⟩

/-- One source-record lookup suffices. All subsequent accesses in the
`some` branch refer to the returned record, independent of the list length. -/
theorem one_record (F : Source n m) (q : Cable (order n m)) :
    cableSign F q=match owner q.1.val.2 with
      | none => decide (q.2.val<2)
      | some e => cableSign (repeated m (F.record e)) q := by
  by_cases old : q.1.val.2.val<n
  · simp [cableSign,decode,owner,old]
  by_cases low : q.1.val.2.val<n+m
  · let i : Fin m := ⟨q.1.val.2.val-n,by omega⟩
    by_cases hits : q.1.val.1.val=(F.left i).val <;>
      simp [cableSign,decode,owner,old,low,Source.record,repeated,preference,i] at hits ⊢ <;>
      simp [hits,preference]
  · let i : Fin m := ⟨q.1.val.2.val-(n+m),by have := q.1.val.2.isLt; unfold order at this; omega⟩
    have far : (F.right i).val≠n+i.val := by have := (F.right i).isLt; omega
    by_cases mid : q.1.val.1.val=n+i.val <;> by_cases end_ : q.1.val.1.val=(F.right i).val <;>
      simp [cableSign,decode,owner,old,low,Source.record,repeated,preference,i] at mid end_ far ⊢ <;>
      simp [mid,end_,far,preference]

def pathTerm (F : Source n m) (s : Fin (order n m)→Bool) (d : Piece m) :=
  edgeCost (preference F d) (s (pair F d).val.1) (s (pair F d).val.2)

def pathEnergy (F : Source n m) (s : Fin (order n m)→Bool) := ∑ d,pathTerm F s d

private theorem repair : ∀ (q a b x y : Bool),edgeCost q a b ≤ edgeCost false a x+edgeCost false x y+edgeCost q b y := by decide
private theorem copied : ∀ (q a b : Bool),edgeCost false a a+edgeCost false a a+edgeCost q b a=edgeCost q a b := by decide

private theorem path_terms (F : Source n m) (s : Fin (order n m)→Bool) (e : Fin m) :
    (∑ j : Fin 3,pathTerm F s (e,j)) =
      edgeCost false (s (original m (F.left e))) (s (first n e)) +
      edgeCost false (s (first n e)) (s (second n e)) +
      edgeCost (F.negative e) (s (original m (F.right e))) (s (second n e)) := by
  simp [Fin.sum_univ_succ,pathTerm,pair,preference,startPair,innerPair,endPair,Nat.add_assoc]

theorem path_lower (F : Source n m) (s : Fin (order n m)→Bool) : sourceEnergy F (restrict s)≤pathEnergy F s := by
  rw [pathEnergy,Fintype.sum_prod_type]
  exact Finset.sum_le_sum (s:=Finset.univ) (fun e _ => by rw [path_terms]; exact repair _ _ _ _ _)

theorem path_extend (F : Source n m) (s : Fin n→Bool) : pathEnergy F (extend F s)=sourceEnergy F s := by
  rw [pathEnergy,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [path_terms,extend_original,extend_original,extend_first,extend_second]
  exact copied _ _ _

private def used (F : Source n m) := Finset.univ.map (⟨pair F,pair_injective F⟩ : Piece m ↪ Increasing (order n m))

private theorem used_card (F : Source n m) : (used F).card=3*m := by
  simp [used,Piece,Nat.mul_comm]

private def slots (F : Source n m) (s : Fin (order n m)→Bool) (q : Increasing (order n m)) :=
  ∑ a : Fin 4,edgeCost (cableSign F (q,a)) (s q.val.1) (s q.val.2)

private theorem active_slots (F : Source n m) (s : Fin (order n m)→Bool) (d : Piece m) :
    slots F s (pair F d) = 1+2*pathTerm F s d := by
  have four : ∀ q a b : Bool,(∑ k : Fin 4,edgeCost (if k.val<3 then q else !q) a b)=1+2*edgeCost q a b := by decide
  simp only [slots,cableSign,decode_pair,pathTerm]
  exact four _ _ _

private theorem vacant_slots (F : Source n m) (s : Fin (order n m)→Bool) (q : Increasing (order n m)) (free : q∉used F) :
    slots F s q=2 := by
  have none : decode F q=none := by
    cases eq : decode F q with
    | none => rfl
    | some d => exact (free (Finset.mem_map.mpr ⟨d,Finset.mem_univ _,pair_of_decode F eq⟩)).elim
  have four : ∀ a b : Bool,(∑ k : Fin 4,edgeCost (decide (k.val<2)) a b)=2 := by decide
  simp only [slots,cableSign,none]
  exact four _ _

theorem logical_energy (F : Source n m) (s : Fin (order n m)→Bool) :
    IsingSignedPatch.logicalEnergy (cableSign F) s=baseline n m+2*pathEnergy F s := by
  let U : Finset (Increasing (order n m)) := Finset.univ
  have card : (used F).card≤Fintype.card (Increasing (order n m)) := Finset.card_le_univ _
  have active : (∑ q∈used F,slots F s q)=3*m+2*pathEnergy F s := by
    rw [used,Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk,active_slots,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum,pathEnergy]
    simp [Nat.mul_comm m 3]
  have vacant : (∑ q∈U\used F,slots F s q)=(Fintype.card (Increasing (order n m))-3*m)*2 := by
    rw [Finset.sum_congr rfl (fun q h => vacant_slots F s q (Finset.mem_sdiff.mp h).2)]
    simp [U,Finset.card_sdiff (Finset.subset_univ _),used_card]
  have split := Finset.sum_sdiff (f:=slots F s) (Finset.subset_univ (used F))
  change (∑ q∈U\used F,slots F s q)+(∑ q∈used F,slots F s q)=_ at split
  rw [vacant,active] at split
  rw [used_card] at card
  rw [IsingSignedPatch.logicalEnergy,Fintype.sum_prod_type]
  change (∑ q,slots F s q)=_
  unfold baseline
  omega

theorem baseline_formula (n m : ℕ) : baseline n m=order n m*(order n m-1)-3*m := by
  have pairs := IsingPatchNetwork.cable_count (order n m)
  rw [Fintype.card_prod,Fintype.card_fin,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin] at pairs
  unfold baseline
  rw [Nat.mul_sub_left_distrib,mul_one]
  omega

def physicalEnergy (F : Source n m) := IsingSignedPatch.physicalEnergy (cableSign F)
def lift (F : Source n m) (s : Fin n→Bool) := IsingSignedPatch.lift (extend F s)
def rounded (_F : Source n m) (x : IsingPatchLayout.State (order n m)) : Fin n→Bool :=
  restrict (m:=m) (IsingSignedPatch.rounded x)

theorem rounded_le (F : Source n m) (x : IsingPatchLayout.State (order n m)) :
    baseline n m+2*sourceEnergy F (rounded F x)≤physicalEnergy F x := by
  have bound := IsingSignedPatch.rounded_le (cableSign F) x
  rw [logical_energy] at bound
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (path_lower F _)) _).trans bound

theorem ground_lower (F : Source n m) {g : ℕ} (h : ∀ s,g≤sourceEnergy F s) (x : IsingPatchLayout.State (order n m)) :
    baseline n m+2*g≤physicalEnergy F x :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (h (rounded F x))) _).trans (rounded_le F x)

theorem lift_energy (F : Source n m) (s : Fin n→Bool) : physicalEnergy F (lift F s)=baseline n m+2*sourceEnergy F s := by
  rw [physicalEnergy,lift,IsingSignedPatch.lift_energy,logical_energy,path_extend]

theorem lift_original (F : Source n m) (s : Fin n→Bool) (v : Fin n) (r c : IsingPatchLayout.Side (order n m)) :
    lift F s (.inl (original m v,r,c))=s v := extend_original F s v

theorem sublevel_iff (F : Source n m) (g : ℕ) :
    (∃ x,physicalEnergy F x≤baseline n m+2*g) ↔ ∃ s,sourceEnergy F s≤g := by
  constructor
  · rintro ⟨x,low⟩
    refine ⟨rounded F x,?_⟩
    have bound := rounded_le F x
    omega
  · rintro ⟨s,low⟩
    exact ⟨lift F s,(lift_energy F s).le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 low) _)⟩

theorem area_bound (n m : ℕ) : Fintype.card (IsingPatchLayout.Rectangle (order n m))≤45*(n+2*m)^4 := by
  change _≤45*(order n m)^4
  rcases Nat.eq_zero_or_pos (order n m) with zero|pos
  · simp [zero,IsingPatchLayout.area]
  · exact IsingSpatialWitness.area_bound _ pos

end PhysicalPnp.IsingListPatch
