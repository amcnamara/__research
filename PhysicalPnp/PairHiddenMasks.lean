import PhysicalPnp.PairShareDensityArchitecture

/-! A systematic encoder can use every nonempty anchor mask except the
singletons already used by its anchor sites. Enumeration is executable. -/

namespace PhysicalPnp.PairHiddenMasks

open PairShareDensity (Mask Site Flat supports offsets)

private def reserved (k : ℕ) : Finset (Mask k) :=
  insert ∅ (Finset.univ.image (fun i : Fin k=>{i}))

def available (k : ℕ) := (Finset.univ : Finset (Mask k)) \ reserved k

theorem membership (s : Mask k) : s∈available k ↔ s≠∅ ∧ ∀i,s≠{i} := by
  simp [available,reserved,eq_comm]

private theorem reserved_count (k : ℕ) : (reserved k).card=k+1 := by
  have fresh : (∅ : Mask k)∉Finset.univ.image (fun i : Fin k=>{i}) := by simp
  simp [reserved,fresh,Finset.card_image_of_injective _ Finset.singleton_injective]

theorem count (k : ℕ) : (available k).card=2^k-(k+1) := by
  rw [available,Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,Fintype.card_finset,
    Fintype.card_fin,reserved_count]

private def selected (fit : k+n+1≤2^k) (i : Fin n) : ↥(available k) :=
  (Encodable.fintypeEquivFin (α:=↥(available k))).symm
    ⟨i.val,by rw [Fintype.card_coe,count]; have := i.isLt; omega⟩

def masks (fit : k+n+1≤2^k) (i : Fin n) := (selected fit i).val

theorem injective (fit : k+n+1≤2^k) : Function.Injective (masks fit) := by
  intro i j h
  have eq : selected fit i=selected fit j := Subtype.ext h
  have indices := (Encodable.fintypeEquivFin (α:=↥(available k))).symm.injective eq
  exact Fin.ext (congrArg (fun t : Fin (Fintype.card ↥(available k))=>t.val) indices)

theorem flat (fit : k+n+1≤2^k) (v : Fin n→Bool) : Flat (supports (masks fit)) (offsets v) :=
  (PairShareDensity.flat_data_iff _ v).mpr
    ⟨fun i=>(membership _).mp (selected fit i).property,injective fit⟩

theorem decoded (fit : k+n+1≤2^k) (v : Fin n→Bool) (r : Fin k→Bool) :
    PairShareDensity.decode (masks fit) (PairShareDensity.encode (masks fit) v r)=v :=
  PairShareDensity.decode_encode ..

theorem hundred : 7+100+1≤2^7 ∧ (available 7).card=120 := by rw [count]; decide

end PhysicalPnp.PairHiddenMasks
