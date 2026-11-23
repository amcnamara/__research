import PhysicalPnp.PairShareDensity
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Finset

/-! A systematic encoding exposes k independent anchor spins. Each data
spin is its logical value XOR the parity on its chosen anchor support.
With at most two anchors in each data support, all-pairs hiding has the
exact capacity of the edges of the complete graph on the anchors. -/
namespace PhysicalPnp.PairShareDensity
open ClauseWalsh (parity)

variable {k n : ℕ}

abbrev Site (k n : ℕ) := Fin k ⊕ Fin n
abbrev Micro (k n : ℕ) := Site k n→Bool

def supports (m : Fin n→Mask k) : Site k n→Mask k := Sum.elim (fun a=>{a}) m
def offsets (v : Fin n→Bool) : Site k n→Bool := Sum.elim (fun _=>false) v

def encode (m : Fin n→Mask k) (v : Fin n→Bool) (r : Anchor k) : Micro k n :=
  fun i=>bit (supports m i) (offsets v i) r

def anchors (x : Micro k n) : Anchor k := fun a=>x (.inl a)

def decode (m : Fin n→Mask k) (x : Micro k n) (i : Fin n) : Bool :=
  x (.inr i) ^^ parity (m i) (anchors x)

@[simp] theorem encode_anchor (m : Fin n→Mask k) (v : Fin n→Bool) (r : Anchor k) (a : Fin k) :
    encode m v r (.inl a)=r a := by simp [encode,bit,supports,offsets]

@[simp] theorem anchors_encode (m : Fin n→Mask k) (v : Fin n→Bool) (r : Anchor k) :
    anchors (encode m v r)=r := funext (encode_anchor m v r)

@[simp] theorem encode_data (m : Fin n→Mask k) (v : Fin n→Bool) (r : Anchor k) (i : Fin n) :
    encode m v r (.inr i)=(v i ^^ parity (m i) r) := rfl

@[simp] theorem decode_encode (m : Fin n→Mask k) (v : Fin n→Bool) (r : Anchor k) :
    decode m (encode m v r)=v := by
  funext i
  simp [decode]

theorem reconstruct (m : Fin n→Mask k) (x : Micro k n) : encode m (decode m x) (anchors x)=x := by
  funext u
  cases u <;> simp [anchors,decode]

def coordinates (m : Fin n→Mask k) : Micro k n ≃ (Fin n→Bool) × Anchor k where
  toFun x := (decode m x,anchors x)
  invFun w := encode m w.1 w.2
  left_inv := reconstruct m
  right_inv w := Prod.ext (decode_encode m w.1 w.2) (anchors_encode m w.1 w.2)

def fiberCoordinates (m : Fin n→Mask k) (v : Fin n→Bool) : {x : Micro k n // decode m x=v} ≃ Anchor k where
  toFun x := anchors x.val
  invFun r := ⟨encode m v r,decode_encode ..⟩
  left_inv x := by
    apply Subtype.ext
    simpa only [x.property] using reconstruct m x.val
  right_inv r := anchors_encode m v r

theorem fiber_card (m : Fin n→Mask k) (v : Fin n→Bool) : Fintype.card {x : Micro k n // decode m x=v}=2^k := by
  rw [Fintype.card_congr (fiberCoordinates m v)]
  simp [Fintype.card_fun]

theorem flat_data_iff (m : Fin n→Mask k) (v : Fin n→Bool) :
    Flat (supports m) (offsets v) ↔ (∀i,m i≠∅ ∧ ∀a,m i≠{a}) ∧ Function.Injective m := by
  rw [flat_iff]
  constructor
  · rintro ⟨nonempty,distinct⟩
    constructor
    · intro i
      refine ⟨nonempty (.inr i),fun a collision=>?_⟩
      exact Sum.noConfusion (distinct (show supports m (.inr i)=supports m (.inl a) from collision))
    · intro i j h
      exact Sum.inr.inj (distinct (show supports m (.inr i)=supports m (.inr j) from h))
  · rintro ⟨good,unique⟩
    constructor
    · intro i
      cases i with
      | inl a => simp [supports]
      | inr j => exact (good j).1
    · intro i j same
      cases i with
      | inl a => cases j with
        | inl b => simpa [supports] using same
        | inr b => exact ((good b).2 a same.symm).elim
      | inr a => cases j with
        | inl b => exact ((good a).2 b same).elim
        | inr b => exact congrArg Sum.inr (unique same)

theorem local_iff (m : Fin n→Mask k) (small : ∀i,(m i).card≤2) (v : Fin n→Bool) :
    Flat (supports m) (offsets v) ↔ (∀i,(m i).card=2) ∧ Function.Injective m := by
  rw [flat_data_iff]
  apply and_congr_left
  intro _
  constructor
  · intro good i
    have pair := good i
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr pair.1)
    have one : (m i).card≠1 := fun eq=>by
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp eq
      exact pair.2 a ha
    have bound := small i
    omega
  · intro count i
    constructor
    · intro eq
      simpa [eq] using count i
    · intro a eq
      simpa [eq] using count i

abbrev PairAddress (k : ℕ) := ↥((Finset.univ : Finset (Fin k)).powersetCard 2)

theorem addresses (k : ℕ) : Fintype.card (PairAddress k)=k.choose 2 := by
  simp [PairAddress,Finset.card_powersetCard]

private def index (fit : n≤k.choose 2) (i : Fin n) : Fin (Fintype.card (PairAddress k)) :=
  ⟨i.val,i.isLt.trans_le (fit.trans_eq (addresses k).symm)⟩

private def selected (fit : n≤k.choose 2) (i : Fin n) : PairAddress k :=
  (Encodable.fintypeEquivFin (α:=PairAddress k)).symm (index fit i)

/-- Take the first n distinct two-anchor supports in a fixed executable
enumeration. Exactly k choose 2 supports are available. -/
def layout (fit : n≤k.choose 2) (i : Fin n) : Mask k := (selected fit i).val

theorem layout_card (fit : n≤k.choose 2) (i : Fin n) : (layout fit i).card=2 :=
  (Finset.mem_powersetCard.mp (selected fit i).property).2

theorem reads_three (m : Fin n→Mask k) (i : Fin n) (count : (m i).card=2) :
    ∃a b : Fin k,a≠b ∧ ∀x : Micro k n,
      decode m x i=(x (.inr i) ^^ x (.inl a) ^^ x (.inl b)) := by
  obtain ⟨a,b,different,shape⟩ := Finset.card_eq_two.mp count
  refine ⟨a,b,different,fun x=>?_⟩
  rw [decode,shape,ClauseWalsh.parity_insert a {b} (by simpa only [Finset.mem_singleton] using different),
    ClauseWalsh.parity_singleton]
  exact (Bool.xor_assoc ..).symm

theorem layout_injective (fit : n≤k.choose 2) : Function.Injective (layout fit) := by
  intro i j same
  have pair : selected fit i=selected fit j := Subtype.ext same
  have eq : index fit i=index fit j := (Encodable.fintypeEquivFin (α:=PairAddress k)).symm.injective pair
  exact Fin.ext (congrArg (fun x : Fin (Fintype.card (PairAddress k))=>x.val) eq)

theorem layout_full (s : Mask k) (h : s.card=2) : ∃i : Fin (k.choose 2),layout (Nat.le_refl _) i=s := by
  let pair : PairAddress k := ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s,h⟩⟩
  let iso := Encodable.fintypeEquivFin (α:=PairAddress k)
  let i := iso pair
  let j : Fin (k.choose 2) := ⟨i.val,i.isLt.trans_eq (addresses k)⟩
  refine ⟨j,?_⟩
  change (iso.symm (index (Nat.le_refl _) j)).val=pair.val
  rw [show index (Nat.le_refl _) j=i from rfl,iso.symm_apply_apply]

theorem layout_flat (fit : n≤k.choose 2) (v : Fin n→Bool) : Flat (supports (layout fit)) (offsets v) :=
  (local_iff _ (fun i=>(layout_card fit i).le) v).mpr ⟨layout_card fit,layout_injective fit⟩

theorem capacity (m : Fin n→Mask k) (small : ∀i,(m i).card≤2) (v : Fin n→Bool)
    (flat : Flat (supports m) (offsets v)) : n≤k.choose 2 := by
  obtain ⟨count,distinct⟩ := (local_iff m small v).mp flat
  let into (i : Fin n) : PairAddress k := ⟨m i,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,count i⟩⟩
  have injection : Function.Injective into := fun _ _ h=>distinct (congrArg Subtype.val h)
  simpa only [Fintype.card_fin,addresses] using Fintype.card_le_of_injective into injection

theorem feasible_iff (k n : ℕ) :
    (∃m : Fin n→Mask k,(∀i,(m i).card≤2) ∧ ∀v,Flat (supports m) (offsets v)) ↔ n≤k.choose 2 :=
  ⟨fun ⟨m,h,f⟩=>capacity m h (fun _=>false) (f _),
    fun fit=>⟨layout fit,fun i=>(layout_card fit i).le,layout_flat fit⟩⟩

theorem hundred_lower (m : Fin 100→Mask k) (small : ∀i,(m i).card≤2) (v : Fin 100→Bool)
    (flat : Flat (supports m) (offsets v)) : 15≤k := by
  have enough := capacity m small v flat
  by_contra h
  have below := Nat.choose_le_choose 2 (show k≤14 by omega)
  have fourteen : Nat.choose 14 2=91 := by decide
  omega

theorem hundred : Nat.choose 14 2=91 ∧ Nat.choose 15 2=105 ∧
    Fintype.card (Site 15 100)=115 ∧ 3*100=300 ∧
    ∀v : Fin 100→Bool,Flat (supports (layout (k:=15) (n:=100) (by decide))) (offsets v) := by
  refine ⟨by decide,by decide,by decide,by decide,layout_flat _⟩

end PhysicalPnp.PairShareDensity
