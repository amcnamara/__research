import PhysicalPnp.VerifierMaskHornPaddingMass

/-! A repeated padded name has a single sign throughout every accepting
mask. Fixing that value leaves exactly three independent choices per
padded row. A suffix mask may be compatible with one or both values. -/
namespace PhysicalPnp.VerifierMaskHornPaddingMass

open BinarySATRaw (code value)
open VerifierMaskHornPadding (block)
open VerifierMaskRigidity (Flags Supported full)
open VerifierProjectionLine (Fiber)
open private side first rest from PhysicalPnp.VerifierMaskHornPaddingMass

def name (ds : Word) := ds.foldr Nat.bit 0

abbrev Fixed (ds : Word) (b : Bool) (R : BinarySATRaw.Formula) :=
  {f : Flags R // ∃a,a (name ds)=b ∧ Supported R a f}

def agrees (b : Bool) (g : Fin 4→Bool) : Bool :=
  if b then (g 0 || g 1) && !(g 2 || g 3) else (g 2 || g 3) && !(g 0 || g 1)

abbrev FixedChoice (b : Bool) := {g : Fin 4→Bool // agrees b g=true}

private theorem admits : ∀(b : Bool) (g : Fin 4→Bool), agrees b g=true ↔
    (∃i,g i=true) ∧ ∀i,g i=true → (b == side i)=true := by decide +kernel

private theorem three (b : Bool) : Nat.card (FixedChoice b)=3 := by
  cases b <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel

private theorem cell_truth (ds : Word) (R : BinarySATRaw.Formula) (a : ℕ→Bool) (i : Fin 4) :
    full (block ds::R) a (0 : Fin (R.length+1)) i=(a (name ds) == side i) := by
  fin_cases i <;> rfl

private def glue (ds : Word) (R : BinarySATRaw.Formula) (head : Fin 4→Bool) (tail : Flags R) : Flags (block ds::R) :=
  fun j=>Fin.cases head (fun i=>tail i) j

private def splitFixed (ds : Word) (R : BinarySATRaw.Formula) (b : Bool) (f : Fixed ds b (block ds::R)) :
    FixedChoice b × Fixed ds b R := by
  refine (⟨first f.val,?_⟩,⟨rest f.val,?_⟩)
  · obtain ⟨a,ab,sat⟩:=f.property
    apply (admits ..).mpr
    refine ⟨sat.1 (0 : Fin (R.length+1)),?_⟩
    intro i on_
    exact (cell_truth ds R a i ▸ sat.2 (0 : Fin (R.length+1)) i on_) |> (fun h=>ab ▸ h)
  · obtain ⟨a,ab,sat⟩:=f.property
    exact ⟨a,ab,(fun j=>sat.1 j.succ),fun j i on_=>sat.2 j.succ i on_⟩

private def glueFixed (ds : Word) (R : BinarySATRaw.Formula) (b : Bool) (p : FixedChoice b × Fixed ds b R) :
    Fixed ds b (block ds::R) := by
  refine ⟨glue ds R p.1.val p.2.val,?_⟩
  obtain ⟨a,ab,valid⟩:=p.2.property
  obtain ⟨used,polarity⟩:=(admits b p.1.val).mp p.1.property
  refine ⟨a,ab,?_,?_⟩
  · intro j
    exact Fin.cases used (fun k=>valid.1 k) j
  · intro j
    refine Fin.cases ?_ (fun k=>valid.2 k) j
    intro i on_
    rw [cell_truth,ab]
    exact polarity i on_

private def oneEquiv (ds : Word) (R : BinarySATRaw.Formula) (b : Bool) :
    Fixed ds b (block ds::R) ≃ FixedChoice b × Fixed ds b R where
  toFun:=splitFixed ds R b
  invFun:=glueFixed ds R b
  left_inv f:=by
    apply Subtype.ext
    funext j
    exact Fin.cases rfl (fun _=>rfl) j
  right_inv p:=by rfl

theorem fixed_prepend (ds : Word) (R : BinarySATRaw.Formula) (b : Bool) :
    Nat.card (Fixed ds b (block ds::R))=3*Nat.card (Fixed ds b R) := by
  rw [Nat.card_congr (oneEquiv ds R b),Nat.card_prod,three]

theorem fixed_repeat (ds : Word) (r : ℕ) (R : BinarySATRaw.Formula) (b : Bool) :
    Nat.card (Fixed ds b (List.replicate r (block ds)++R))=3^r*Nat.card (Fixed ds b R) := by
  induction r with
  | zero=>simp
  | succ r ih=>rw [List.replicate_succ,List.cons_append,fixed_prepend,ih,pow_succ',Nat.mul_assoc]

private def forget (ds : Word) (R : BinarySATRaw.Formula) (b : Bool) (f : Fixed ds b R) : GoodFlags R :=
  ⟨f.val,f.property.elim (fun a h=>⟨a,h.2⟩)⟩

private def eraseSign (ds : Word) (R : BinarySATRaw.Formula) : Fixed ds false R ⊕ Fixed ds true R → GoodFlags R :=
  Sum.elim (forget ds R false) (forget ds R true)

private theorem onto (ds : Word) (R : BinarySATRaw.Formula) : Function.Surjective (eraseSign ds R) := by
  intro f
  obtain ⟨a,sat⟩:=f.property
  cases bit:a (name ds) with
  | false=>exact ⟨.inl ⟨f.val,a,bit,sat⟩,rfl⟩
  | true=>exact ⟨.inr ⟨f.val,a,bit,sat⟩,rfl⟩

private theorem apart (ds : Word) (R : BinarySATRaw.Formula)
    (f : Fixed ds false (block ds::R)) (g : Fixed ds true (block ds::R)) : f.val≠g.val := by
  intro same
  obtain ⟨a,af,fs⟩:=f.property
  obtain ⟨b,bt,gs⟩:=g.property
  obtain ⟨i,atF⟩:=fs.1 (0 : Fin (R.length+1))
  have off:=fs.2 (0 : Fin (R.length+1)) i atF
  have on_:=gs.2 (0 : Fin (R.length+1)) i (same ▸ atF)
  rw [cell_truth,af] at off
  rw [cell_truth,bt] at on_
  cases side i <;> simp_all

private theorem uniqueSign (ds : Word) (R : BinarySATRaw.Formula) : Function.Injective (eraseSign ds (block ds::R)) := by
  rintro (f|f) (g|g) same
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : GoodFlags (block ds::R)=>z.val) same))
  · exact False.elim (apart ds R f g (congrArg Subtype.val same))
  · exact False.elim (apart ds R g f (congrArg Subtype.val same.symm))
  · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : GoodFlags (block ds::R)=>z.val) same))

/-- The sum counts a suffix mask twice exactly when it extends to both
values of the padded name. -/
noncomputable def compatibleCount (ds : Word) (R : BinarySATRaw.Formula) :=
  Nat.card (Fixed ds false R)+Nat.card (Fixed ds true R)

theorem compatible_bounds (ds : Word) (R : BinarySATRaw.Formula) :
    Nat.card (Fiber (code R) true)≤compatibleCount ds R ∧ compatibleCount ds R≤2*Nat.card (Fiber (code R) true) := by
  rw [←flag_card]
  have lower:=Nat.card_le_card_of_surjective _ (onto ds R)
  rw [Nat.card_sum] at lower
  have each (b : Bool) : Nat.card (Fixed ds b R)≤Nat.card (GoodFlags R) :=
    Nat.card_le_card_of_injective (forget ds R b) (fun _ _ eq=>Subtype.ext (congrArg (fun z : GoodFlags R=>z.val) eq))
  exact ⟨lower,by have := each false; have := each true; unfold compatibleCount; omega⟩

/-- For one or more rows on one name, this is an equality for each
actual suffix. Only its compatibility with that one name enters. -/
theorem repeat_exact (ds : Word) (r : ℕ) (R : BinarySATRaw.Formula) :
    Nat.card (Fiber (code (List.replicate (r+1) (block ds)++R)) true)=3^(r+1)*compatibleCount ds R := by
  let T:=List.replicate (r+1) (block ds)++R
  have sum_ : Nat.card (Fixed ds false T ⊕ Fixed ds true T)=Nat.card (GoodFlags T) :=
    Nat.card_eq_of_bijective _ ⟨uniqueSign ds (List.replicate r (block ds)++R),onto ds T⟩
  rw [←flag_card,←sum_,Nat.card_sum]
  change Nat.card (Fixed ds false (List.replicate (r+1) _++R))+Nat.card (Fixed ds true (List.replicate (r+1) _++R))=_
  rw [fixed_repeat,fixed_repeat,compatibleCount,Nat.mul_add]

end PhysicalPnp.VerifierMaskHornPaddingMass
