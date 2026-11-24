import PhysicalPnp.ProjectionPaddingNative
import PhysicalPnp.VerifierMaskSlotWriter
import PhysicalPnp.VerifierProjectionLineClean
import PhysicalPnp.HistoryWriterReduction

/-! A promise on the padded public keys suffices. Every work register returns
to its prepared value. Only the indicated input flags need be private. -/
namespace PhysicalPnp.ProjectionPadding

open VerifierMaskSlots (slots next masks)
open VerifierProjectionLine (read)
open HistoryWriter.RecordCode (blank tokens)
open private prepared_observation from PhysicalPnp.VerifierProjectionLineClean

/-- Public Boolean addresses of the flags that may vary. -/
def ports (y : Word) := slots .top y

private theorem pass_digits (k : ℕ) (s : Word) :
    slots .tag (blank k++s)=List.replicate (2*k) false++slots .tag s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show blank (k+1)=[true,false]++blank k by simp [blank,tokens,List.replicate_succ]]
    change false::false::slots .tag (blank k++s)=_
    rw [ih,show 2*(k+1)=2+(2*k) by omega,List.replicate_add]
    rfl

/-- Addresses 2 and 2k+5 are the only open flags in the emitted clause. -/
theorem ports_prepend (k : ℕ) (x : Word) : ports (prepend k x)=
    [false,false,true]++List.replicate (2*k) false++[false,false,true,false,false]++ports x := by
  change slots .top (header k++x)=_
  simp only [header,List.append_assoc,List.cons_append,List.nil_append]
  change false::false::true::slots .tag (blank k++(false::true::false::false::false::x))=_
  rw [pass_digits]
  simp [ports,slots,next]

theorem port_count (d : ℕ) (x : Word) :
    (ports (record d x)).count true=2+(ports x).count true := by
  rw [record,ports_prepend]
  simp [List.count_cons,List.count_replicate]; omega

theorem source_bound (d : ℕ) (x : Word) :
    (ports (record d x)).count true≤2+x.length/3 := by
  rw [port_count]
  have h:=VerifierMaskSlots.third x
  unfold ports
  omega

theorem powered_bound (d : ℕ) (x : Word) :
    ((ports (record d x)).count true)^d≤(record d x).length := by
  have h:=source_bound d x
  exact (Nat.pow_le_pow_left (show (ports (record d x)).count true≤x.length+2 by omega) d).trans (private_width d x)

theorem writes_ports (d : ℕ) : MachineReduction.Writes (fun x=>ports (record d x)) :=
  HistoryWriter.writes_comp (writes d) VerifierMaskSlots.Writer.writes

/-- The flag list is unrestricted at each true address and zero everywhere else. -/
theorem masks_iff (s w : Word) : w∈masks s ↔
    w.length=s.length ∧ ∀ j : ℕ,w[j]?=some true → s[j]?=some true := by
  have cons (s w : Word) (p b : Bool) :
      (∀ j : ℕ,(b::w)[j]?=some true → (p::s)[j]?=some true) ↔
        (b=true → p=true) ∧ (∀ j : ℕ,w[j]?=some true → s[j]?=some true) := by
    constructor
    · intro h
      exact ⟨by simpa using h 0,fun j=>h (j+1)⟩
    · rintro ⟨head,tail⟩ (_|j)
      · simpa using head
      · exact tail j
  induction s generalizing w with
  | nil => cases w <;> simp [masks]
  | cons p s ih =>
    cases w with
    | nil => cases p <;> simp [masks]
    | cons b w =>
      cases p <;> cases b <;>
        simp [masks,ih,cons]

/-- This comparison of full microstates specifies all scratch cells, public
input bits and the verdict port. The quantified word ranges over private
flags only, with the other positions publicly pinned to zero. -/
def Attains (y : Word) : Prop := ∃w∈masks (ports y),
  VerifierProjectionLine.Clean.evolution y.length (VerifierProjectionLine.Clean.prepared y w false)=
    VerifierProjectionLine.Clean.prepared y w true

private theorem clean_iff (y w : Word) :
    VerifierProjectionLine.Clean.evolution y.length (VerifierProjectionLine.Clean.prepared y w false)=
      VerifierProjectionLine.Clean.prepared y w true ↔ read y w=true := by
  constructor
  · intro h
    have obs:=VerifierProjectionLine.Clean.observed y w false
    rw [h,prepared_observation,Bool.false_xor] at obs
    exact (congrArg Prod.snd obs).symm
  · intro h
    simp [VerifierProjectionLine.Clean.clean,h]

theorem attains_iff (y : Word) : Attains y ↔ HistoryCNF.binarySATLanguage y=true := by
  rw [←VerifierProjectionLine.fiber_iff]
  constructor
  · rintro ⟨w,hw,hit⟩
    exact ⟨w,((masks_iff _ _).mp hw).1.trans (VerifierMaskSlots.slot_length _ _),(clean_iff _ _).mp hit⟩
  · rintro ⟨w,len,hit⟩
    have accepted:=(VerifierProjectionLine.read_eq y w len.le).symm.trans hit
    have supported:=List.mem_filter.mp ((VerifierMaskSlots.mem_iff y w).mpr accepted)
    exact ⟨w,supported.1,(clean_iff _ _).mpr hit⟩

theorem record_attains (d : ℕ) (x : Word) :
    Attains (record d x) ↔ HistoryCNF.binarySATLanguage x=true := by
  rw [attains_iff,record,sat_prepend]

/-- The reader is required to be correct only on the emitted records. Its
input is their public raw word. It receives no private mask or witness. -/
def Correct (d : ℕ) (L : Language) := ∀x,L (record d x)=true ↔ Attains (record d x)

theorem reader_iff (d : ℕ) : (∃ L : Language,InP L ∧ Correct d L) ↔ PEqualsNP := by
  constructor
  · rintro ⟨L,fast,correct⟩
    apply HistoryWriter.Reduction.raw_sat_iff.mp
    have eq : L ∘ record d=HistoryCNF.binarySATLanguage :=
      funext (fun x=>Bool.eq_iff_iff.mpr ((correct x).trans (record_attains d x)))
    exact eq ▸ MachineReduction.pullback (record d) (writes d) fast
  · intro same
    exact ⟨_,HistoryWriter.Reduction.raw_sat_iff.mpr same,fun x=>(attains_iff _).symm⟩

end PhysicalPnp.ProjectionPadding
