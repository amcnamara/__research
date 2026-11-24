import PhysicalPnp.VerifierMaskHornPaddingMassRepeat

/-! Padding with distinct fresh names attains the six-pattern bound. Here
the comparison is exact on the empty source for every number of rows. -/
namespace PhysicalPnp.VerifierMaskHornPaddingMass

open BinarySATRaw (code value)
open VerifierMaskHornPadding (records block)
open VerifierMaskRigidity (full Supported Flags)
open VerifierProjectionLine (Fiber)
open VerifierMaskSlotSuperposition (h born born_count)
open private numeral from PhysicalPnp.FixedSearchLast

def Fresh (ds : Word) (R : BinarySATRaw.Formula) : Prop :=
  ∀(j : Fin R.length) (i : Fin (R.get j).length),(value ((R.get j).get i)).1≠name ds

private def fixedFresh (ds : Word) (R : BinarySATRaw.Formula) (b : Bool) (fresh : Fresh ds R) :
    Fixed ds b R ≃ GoodFlags R where
  toFun f:=⟨f.val,f.property.elim (fun a good=>⟨a,good.2⟩)⟩
  invFun f:=⟨f.val,by
    obtain ⟨a,good⟩:=f.property
    refine ⟨Function.update a (name ds) b,Function.update_self ..,good.1,?_⟩
    intro j i hit
    have original:=good.2 j i hit
    simpa only [full,VerifierMaskRigidity.truth,Function.update_of_ne (fresh j i)] using original⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem fresh_exact (ds : Word) (R : BinarySATRaw.Formula) (fresh : Fresh ds R) :
    Nat.card (Fiber (code (block ds::R)) true)=6*Nat.card (Fiber (code R) true) := by
  have each (b : Bool) : Nat.card (Fixed ds b R)=Nat.card (Fiber (code R) true) :=
    (Nat.card_congr (fixedFresh ds R b fresh)).trans (flag_card R)
  have whole:=repeat_exact ds 0 R
  simp only [Nat.zero_add,List.replicate_one,List.singleton_append,pow_one,compatibleCount,each] at whole
  omega

private theorem outside (i : ℕ) (rest : List ℕ) (newName : i∉rest) :
    Fresh i.bits (rest.map (fun j=>block j.bits)) := by
  intro j k
  obtain ⟨u,hu,eq⟩:=List.mem_map.mp (List.get_mem (rest.map (fun v=>block v.bits)) j)
  let l:=((rest.map (fun v=>block v.bits)).get j).get k
  have literal_:l∈block u.bits := eq ▸ List.get_mem _ k
  have val_:(value l).1=u := by
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at literal_
    rcases literal_ with h|h|h|h <;> rw [h] <;> exact numeral u
  change (value l).1≠name i.bits
  rw [val_,name,numeral]
  exact fun same=>newName (same ▸ hu)

private theorem base : Nat.card (Fiber (code []) true)=1 := by
  rw [←flag_card]
  haveI : Unique (GoodFlags []) :=
    ⟨⟨⟨fun j=>Fin.elim0 j,fun _=>false,(fun j=>Fin.elim0 j),fun j=>Fin.elim0 j⟩⟩,
      fun _=>Subtype.ext (funext (fun j=>Fin.elim0 j))⟩
  exact Nat.card_unique

theorem distinct_exact (names : List ℕ) (apart : names.Nodup) :
    Nat.card (Fiber (code (names.map (fun i=>block i.bits))) true)=6^names.length := by
  induction names with
  | nil=>exact base
  | cons i names ih=>
    obtain ⟨newName,unique⟩:=List.nodup_cons.mp apart
    simp only [List.map_cons,List.length_cons,pow_succ']
    rw [fresh_exact _ _ (outside i names newName),ih unique]

theorem distinct_pad (r : ℕ) : Nat.card (Fiber (VerifierMaskHornPadding.pad r (code [])) true)=6^r := by
  rw [VerifierMaskHornPadding.pad_code,List.append_nil]
  simpa [VerifierMaskHornPadding.rawRows] using distinct_exact (List.range r) List.nodup_range

theorem distinct_probability (r : ℕ) : born (VerifierMaskHornPadding.pad r (code []))=(3/8:ℝ)^r := by
  have zero:h (code [])=0 := rfl
  rw [born_count,distinct_pad,pad_slots,zero,Nat.add_zero,pow_mul,Nat.cast_pow,Nat.cast_ofNat,←div_pow]
  norm_num

end PhysicalPnp.VerifierMaskHornPaddingMass
