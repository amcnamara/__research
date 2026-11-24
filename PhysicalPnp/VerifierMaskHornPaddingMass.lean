import PhysicalPnp.VerifierMaskHornPadding
import PhysicalPnp.VerifierMaskRigidityUnion

/-! The syntactically independent flags in a padded row do not give
independent accepted choices. Of its sixteen flag patterns, precisely six
are nonempty and select a single sign of its common numeric name. Dropping
the row preserves acceptance of the suffix regardless of name sharing. -/
namespace PhysicalPnp.VerifierMaskHornPaddingMass

open BinarySATRaw (code value)
open VerifierMaskHornPadding (block records)
open VerifierMaskRigidity (Flags Supported full mask)
open VerifierMaskSlots (candidates)
open VerifierProjectionLine (Fiber)

abbrev GoodFlags (R : BinarySATRaw.Formula) := {f : Flags R // ∃a,Supported R a f}

private def masked (R : BinarySATRaw.Formula) (g : GoodFlags R) : (candidates (code R)).toFinset :=
  ⟨mask R g.val,List.mem_toFinset.mpr ((VerifierMaskSlots.mem_iff ..).mpr
    (g.property.elim (fun a h=>VerifierMaskRigidity.accepts_mask R a g.val h)))⟩

private theorem masked_bijective (R : BinarySATRaw.Formula) : Function.Bijective (masked R) := by
  refine ⟨fun f g eq=>Subtype.ext (VerifierMaskRigidity.mask_injective R (congrArg Subtype.val eq)),?_⟩
  intro w
  have accepted:=(VerifierMaskSlots.mem_iff ..).mp (List.mem_toFinset.mp w.property)
  obtain ⟨a,_,membership⟩:=(VerifierMaskRigidity.accepts_iff_fixed R w.val).mp accepted
  obtain ⟨f,supported,same⟩:=(VerifierMaskRigidity.mem_fixed ..).mp membership
  exact ⟨⟨f,a,supported⟩,Subtype.ext same⟩

theorem flag_card (R : BinarySATRaw.Formula) : Nat.card (GoodFlags R)=Nat.card (Fiber (code R) true) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (masked_bijective R)),Nat.card_eq_fintype_card,Fintype.card_coe,
    List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup _),VerifierMaskEntropy.card_fiber]

private def side (i : Fin 4) := decide (i.val<2)

def coherent (g : Fin 4→Bool) := (g 0 || g 1) ^^ (g 2 || g 3)
abbrev RowChoice := {g : Fin 4→Bool // coherent g=true}

theorem six : Nat.card RowChoice=6 := by rw [Nat.card_eq_fintype_card]; decide +kernel

private theorem allowed : ∀(a : Bool) (g : Fin 4→Bool),
    (∃i,g i=true) → (∀i,g i=true → (a == side i)=true) → coherent g=true := by decide +kernel

private def first {ds : Word} {R : BinarySATRaw.Formula} (f : Flags (block ds::R)) : Fin 4→Bool :=
  f (0 : Fin (R.length+1))
private def rest {c : List BinarySATRaw.Literal} {R : BinarySATRaw.Formula} (f : Flags (c::R)) : Flags R :=
  fun j=>f j.succ

private theorem first_coherent (ds : Word) (R : BinarySATRaw.Formula) (f : Flags (block ds::R))
    (a : ℕ→Bool) (good : Supported _ a f) : coherent (first f)=true := by
  apply allowed (a (ds.foldr Nat.bit 0)) _ (good.1 (0 : Fin (R.length+1)))
  intro i selected
  have local_:=good.2 (0 : Fin (R.length+1)) i selected
  fin_cases i <;> simpa [full,VerifierMaskRigidity.truth,value,block,side] using local_

private def split (ds : Word) (R : BinarySATRaw.Formula) (s : GoodFlags (block ds::R)) : RowChoice × GoodFlags R :=
  (⟨first s.val,s.property.elim (fun a h=>first_coherent ds R s.val a h)⟩,
   ⟨rest s.val,s.property.elim (fun a h=>⟨a,(fun j=>h.1 j.succ),fun j i on_=>h.2 j.succ i on_⟩)⟩)

private theorem split_injective (ds : Word) (R : BinarySATRaw.Formula) : Function.Injective (split ds R) := by
  intro f g eq
  have head:=congrArg (fun p : RowChoice × GoodFlags R=>p.1.val) eq
  have tail:=congrArg (fun p : RowChoice × GoodFlags R=>p.2.val) eq
  apply Subtype.ext
  funext j
  exact Fin.cases head (fun k=>congrFun tail k) j

theorem prepend_upper (ds : Word) (R : BinarySATRaw.Formula) :
    Nat.card (Fiber (code (block ds::R)) true)≤6*Nat.card (Fiber (code R) true) := by
  rw [←flag_card,←flag_card]
  calc
    _ ≤ Nat.card (RowChoice × GoodFlags R) := Nat.card_le_card_of_injective _ (split_injective ds R)
    _ = _ := by rw [Nat.card_prod,six]

private theorem none_zero (x : Word) (unreadable : HistoryCNF.parse x=none) : Nat.card (Fiber x true)=0 := by
  rw [VerifierMaskEntropy.card_fiber,List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w mem
  have hit:=(VerifierMaskSlots.mem_iff x w).mp mem
  have yes:=(BinarySATGrammar.sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp hit⟩
  obtain ⟨F,parsed,_⟩:=(HistoryCNF.binarySATLanguage_correct x).mp yes
  simp [unreadable] at parsed

private theorem add_many (names : List Word) (R : BinarySATRaw.Formula) :
    Nat.card (Fiber (code (names.map block++R)) true)≤6^names.length*Nat.card (Fiber (code R) true) := by
  induction names with
  | nil=>simp
  | cons ds ss ih=>
    have step:=prepend_upper ds (ss.map block++R)
    simp only [List.map_cons,List.cons_append,List.length_cons,pow_succ']
    exact step.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 6 ih)

/-- The bound compares two accepting fibers. It permits repeated padding
names and arbitrary spellings or malformed bytes in the public suffix. -/
theorem records_upper (names : List Word) (x : Word) :
    Nat.card (Fiber (records (names.map block)++x) true)≤6^names.length*Nat.card (Fiber x true) := by
  cases parse:HistoryCNF.parse x with
  | none=>
    have whole:HistoryCNF.parse (records (names.map block)++x)=none := by
      rw [VerifierMaskHornPadding.parse_records,parse]; rfl
    rw [none_zero _ whole,none_zero _ parse,Nat.mul_zero]
  | some F=>
    obtain ⟨R,rfl,_⟩:=(BinarySATRaw.parse_iff ..).mp parse
    rw [VerifierMaskHornPadding.concat]
    exact add_many names R

theorem pad_upper (r : ℕ) (x : Word) : Nat.card (Fiber (VerifierMaskHornPadding.pad r x) true)≤
    6^r*Nat.card (Fiber x true) := by
  simpa [VerifierMaskHornPadding.pad,VerifierMaskHornPadding.prefix_eq,VerifierMaskHornPadding.rawRows,
    List.map_map,Function.comp_def] using records_upper ((List.range r).map Nat.bits) x

theorem one_mass (ds x : Word) : Nat.card (Fiber ((true::BinarySATRaw.clauseCode (block ds))++x) true)≤
    6*Nat.card (Fiber x true) := by simpa [records] using records_upper [ds] x

end PhysicalPnp.VerifierMaskHornPaddingMass
