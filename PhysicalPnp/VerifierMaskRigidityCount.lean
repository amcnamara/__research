import PhysicalPnp.VerifierMaskRigidityMarks

/-! For a fixed assignment the nonempty subsets of true literal occurrences
can be chosen independently in each clause. The resulting raw masks are
distinct. A partial selection may be compatible with several assignments. -/
namespace PhysicalPnp.VerifierMaskRigidity

open Std.Sat
open BinarySATRaw (value meaning)

abbrev TrueSites (R : BinarySATRaw.Formula) (a : ℕ→Bool) (j : Fin R.length) :=
  {i : Fin (R.get j).length // full R a j i=true}

abbrev Pick (α : Type*) := {s : Finset α // s≠∅}
abbrev Picks (R : BinarySATRaw.Formula) (a : ℕ→Bool) := (j : Fin R.length) → Pick (TrueSites R a j)

def flagsOf (R : BinarySATRaw.Formula) (a : ℕ→Bool) (p : Picks R a) : Flags R :=
  fun j i=>if h : full R a j i=true then decide (⟨i,h⟩∈(p j).val) else false

theorem picks_supported (R : BinarySATRaw.Formula) (a : ℕ→Bool) (p : Picks R a) :
    Supported R a (flagsOf R a p) := by
  constructor
  · intro j
    obtain ⟨i,member⟩:=Finset.nonempty_iff_ne_empty.mpr (p j).property
    exact ⟨i.val,by simpa [flagsOf,i.property] using member⟩
  · intro j i yes
    by_contra! h
    simp [flagsOf,h] at yes

theorem flagsOf_injective (R : BinarySATRaw.Formula) (a : ℕ→Bool) : Function.Injective (flagsOf R a) := by
  intro p q eq
  funext j
  apply Subtype.ext
  ext i
  have bit:=congrFun (congrFun eq j) i.val
  simpa [flagsOf,i.property,decide_eq_decide] using bit

theorem supported_iff (R : BinarySATRaw.Formula) (a : ℕ→Bool) (f : Flags R) :
    Supported R a f ↔ ∃p : Picks R a,flagsOf R a p=f := by
  refine ⟨fun h=>?_,fun ⟨p,eq⟩=>eq ▸ picks_supported R a p⟩
  let row (j : Fin R.length) := Finset.univ.filter (fun i : TrueSites R a j=>f j i.val)
  have nonempty_ (j : Fin R.length) : row j≠∅ := by
    obtain ⟨i,hi⟩:=h.1 j
    exact Finset.nonempty_iff_ne_empty.mp ⟨⟨i,h.2 j i hi⟩,by simp [row,hi]⟩
  refine ⟨fun j=>⟨row j,nonempty_ j⟩,?_⟩
  funext j i
  by_cases ok : full R a j i=true
  · simp [flagsOf,ok,row]
  · have no : f j i=false := Bool.eq_false_iff.mpr (fun yes=>ok (h.2 j i yes))
    simp [flagsOf,ok,no]

private theorem card_index (xs : List α) (p : α→Bool) :
    Fintype.card {i : Fin xs.length // p (xs.get i)=true}=xs.countP p := by
  have sum_ (ys : List α) : (∑i : Fin ys.length,if p (ys.get i) then 1 else 0)=ys.countP p := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      change (∑i : Fin (ys.length+1),if p ((y::ys).get i) then 1 else 0)=_
      rw [Fin.sum_univ_succ,List.countP_cons]
      change (if p y then 1 else 0)+(∑i : Fin ys.length,if p (ys.get i) then 1 else 0)=_
      rw [ih,Nat.add_comm]
  rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact sum_ xs

theorem true_count (R : BinarySATRaw.Formula) (a : ℕ→Bool) (j : Fin R.length) :
    Fintype.card (TrueSites R a j)=((R.get j).map value).countP (truth a) := by
  rw [List.countP_map]
  exact card_index (R.get j) (truth a ∘ value)

@[simp] private theorem card_pick (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (Pick α)=2^Fintype.card α-1 := by
  change Fintype.card {s : Finset α // ¬ s=∅}=_
  simp

/-- All and only the masks compatible with this assignment's true sites. -/
def fixedMasks (R : BinarySATRaw.Formula) (a : ℕ→Bool) : Finset Word :=
  Finset.univ.image (fun p : Picks R a=>mask R (flagsOf R a p))

theorem mem_fixed (R : BinarySATRaw.Formula) (a : ℕ→Bool) (w : Word) :
    w∈fixedMasks R a ↔ ∃f,Supported R a f ∧ mask R f=w := by
  simp only [fixedMasks,Finset.mem_image,Finset.mem_univ,true_and,supported_iff]
  constructor
  · rintro ⟨p,rfl⟩; exact ⟨_,⟨p,rfl⟩,rfl⟩
  · rintro ⟨f,⟨p,rfl⟩,rfl⟩; exact ⟨p,rfl⟩

theorem fixed_count (R : BinarySATRaw.Formula) (a : ℕ→Bool) :
    (fixedMasks R a).card=((meaning R).map (fun c=>2^c.countP (truth a)-1)).prod := by
  unfold fixedMasks
  have inj : Function.Injective (fun p : Picks R a=>mask R (flagsOf R a p)) := (mask_injective R).comp (flagsOf_injective R a)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
  change Fintype.card ((j : Fin R.length) → Pick (TrueSites R a j))=_
  rw [Fintype.card_pi]
  simp only [card_pick,true_count]
  rw [←Fin.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem <;> simp [meaning]

theorem fixed_accepted (R : BinarySATRaw.Formula) (a : ℕ→Bool) (w : Word) (h : w∈fixedMasks R a) :
    BinarySATVerifier.accepts (BinarySATRaw.code R) w=true := by
  obtain ⟨f,good,rfl⟩:=(mem_fixed _ _ _).mp h
  exact accepts_mask _ _ _ good

theorem product_bound (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F) (a : ℕ→Bool) :
    (F.map (fun c=>2^c.countP (truth a)-1)).prod≤Nat.card (VerifierProjectionLine.Fiber x true) := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp parsed
  rw [←fixed_count,VerifierMaskEntropy.card_fiber]
  have h : fixedMasks R a⊆(VerifierMaskSlots.candidates (BinarySATRaw.code R)).toFinset :=
    fun w mem=>List.mem_toFinset.mpr ((VerifierMaskSlots.mem_iff _ _).mpr (fixed_accepted R a w mem))
  simpa [List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup _)] using Finset.card_le_card h

end PhysicalPnp.VerifierMaskRigidity
