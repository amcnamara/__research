import PhysicalPnp.TotalWitnessBitPins
import PhysicalPnp.TotalWitnessBitPullback
import PhysicalPnp.OptimalCertificates

/-! Unanimous, always-satisfiable output images provide certificates for
both truth values. Two tagged ordinary SAT reductions characterize precisely
NP intersect coNP. For raw SAT itself this is equivalent to NP = coNP. -/
namespace PhysicalPnp.TotalWitnessBit

open MachineReduction (Writes)
open OptimalCertificates (complement InCoNP NPEqualsCoNP)
open HistoryCNF (binarySATLanguage BinarySAT)
open Std.Sat

/-- A native writer for each of the two fixed tags, applied to the same input. -/
def Tagged (L : Language) := ∃ tests : Bool→Word→Word, (∀b, Writes (tests b)) ∧
  ∀ x b, BinarySAT (tests b x) ↔ L x=b

theorem tagged_of_forces {L : Language} {f : Word→Word} (writer : Writes f) (forced : Forces L f) :
    Tagged L :=
  ⟨fun b=>pin b ∘ f,fun b=>HistoryWriter.writes_comp writer (writes_pin b),signed_test forced⟩

theorem tagged_iff (L : Language) : Tagged L ↔ InNP L ∧ InCoNP L := by
  constructor
  · rintro ⟨tests,writes,correct⟩
    have yes : L=binarySATLanguage ∘ tests true := by
      funext x
      exact Bool.eq_iff_iff.mpr ((correct x true).symm.trans (HistoryCNF.binarySATLanguage_correct _).symm)
    have no : complement L=binarySATLanguage ∘ tests false := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simpa [complement] using (correct x false).symm.trans (HistoryCNF.binarySATLanguage_correct _).symm
    exact ⟨yes ▸ sat_preimage _ (writes true),show InNP (complement L) from no ▸ sat_preimage _ (writes false)⟩
  · rintro ⟨positive,negative⟩
    obtain ⟨yes,wy,hy⟩:=HistoryWriter.Reduction.many_one positive
    obtain ⟨no,wn,hn⟩:=HistoryWriter.Reduction.many_one negative
    refine ⟨fun b=>if b then yes else no,?_,?_⟩
    · intro b; cases b <;> first | exact wy | exact wn
    · intro x b
      cases b with
      | false =>
        change BinarySAT (no x) ↔ L x=false
        rw [←HistoryCNF.binarySATLanguage_correct,←hn]
        simp [complement]
      | true =>
        change BinarySAT (yes x) ↔ L x=true
        rw [←HistoryCNF.binarySATLanguage_correct,←hy]

private theorem complete_to_eq (no : InCoNP binarySATLanguage) : NPEqualsCoNP := by
  have close (L : Language) (np : InNP L) : InNP (complement L) := by
    obtain ⟨f,writer,same⟩:=HistoryWriter.Reduction.many_one np
    have eq : complement L=complement binarySATLanguage ∘ f := funext fun x=>congrArg Bool.not (same x)
    exact eq ▸ np_preimage f writer no
  intro L
  exact ⟨close L,fun h=>by simpa only [OptimalCertificates.twice] using close (complement L) h⟩

theorem npconp_iff_tagged : NPEqualsCoNP ↔ Tagged binarySATLanguage :=
  ⟨fun eq=>(tagged_iff _).mpr ⟨BinarySATMembership.inNP,(eq _).mp BinarySATMembership.inNP⟩,
   fun both=>complete_to_eq ((tagged_iff _).mp both).2⟩

theorem npconp_of_forces {f : Word→Word} (writer : Writes f) (forced : Forces binarySATLanguage f) :
    NPEqualsCoNP := npconp_iff_tagged.mpr (tagged_of_forces writer forced)

/-- The numeric tag can be any fixed address. Prefixing its complete unit row
works with the exact binary spelling produced by the writer. -/
def pinAt (tag : ℕ) (b : Bool) (y : Word) : Word :=
  (true::BinarySATRaw.clauseCode [(tag.bits,b)])++y

theorem writes_pinAt (tag : ℕ) (b : Bool) : Writes (pinAt tag b) := writes_prepend _

theorem pinAt_iff {y : Word} {F : CNF ℕ} (parsed : HistoryCNF.parse y=some F) (tag : ℕ) (b : Bool) :
    BinarySAT (pinAt tag b y) ↔ ∃ a : ℕ→Bool,F.eval a=true ∧ a tag=b := by
  obtain ⟨rows,rfl,rfl⟩:=(BinarySATRaw.parse_iff ..).mp parsed
  have numeral (n : ℕ) : n.bits.foldr Nat.bit 0=n := by
    induction n using Nat.binaryRec' with
    | z => simp
    | f b n h ih => simp [Nat.bits_append_bit n b h,ih]
  have parse : HistoryCNF.parse (pinAt tag b (BinarySATRaw.code rows)) =
      some ([(tag,b)]::BinarySATRaw.meaning rows) := by
    change HistoryCNF.parse (BinarySATRaw.code ([(tag.bits,b)]::rows))=_
    rw [BinarySATRaw.parse_code]
    simp [BinarySATRaw.meaning,BinarySATRaw.value,numeral]
  simp [BinarySAT,parse,CNF.eval,CNF.Clause.eval,and_comm]

/-- This formulation only promises the hardware interpretation on actual,
well-formed source formulas. Its behavior on every other word is unrestricted
apart from the polynomial deadline of its fixed writer. -/
def ForcesOnFormulas (tag : ℕ) (f : Word→Word) : Prop :=
  ∀ x (input : CNF ℕ), HistoryCNF.parse x=some input → ∃ F : CNF ℕ,
    HistoryCNF.parse (f x)=some F ∧ (∃a,F.eval a=true) ∧
    ∀a,F.eval a=true → a tag=binarySATLanguage x

private theorem well_formed_reduction {L : Language} (h : InNP L) :
    ∃g : Word→Word,Writes g ∧ (∀x,L x=binarySATLanguage (g x)) ∧
      ∀x,∃ input : CNF ℕ,HistoryCNF.parse (g x)=some input := by
  obtain ⟨V,s,t,total,accept⟩:=h
  refine ⟨HistoryWriter.Reduction.output V s t,HistoryWriter.Reduction.writes V s t,?_,?_⟩
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [HistoryCNF.binarySATLanguage_correct]
    exact (accept x).trans (HistoryWriter.Reduction.padded_iff V x _ _ (total x)).symm
  · intro x
    exact ⟨_,HistoryWriter.Logical.parse ..⟩

/-- A single fixed writer and one fixed visible coordinate suffice. It need
only produce its satisfiable, unanimous image on well-formed inputs. -/
theorem npconp_of_forced_formulas (tag : ℕ) {f : Word→Word} (writer : Writes f)
    (forced : ForcesOnFormulas tag f) : NPEqualsCoNP := by
  have close (L : Language) (np : InNP L) : InNP (complement L) := by
    obtain ⟨g,written,same,parsed⟩:=well_formed_reduction np
    let test:=pinAt tag false ∘ f ∘ g
    have records : Writes test := HistoryWriter.writes_comp (HistoryWriter.writes_comp written writer)
      (writes_pinAt tag false)
    have word : complement L=binarySATLanguage ∘ test := by
      funext x
      obtain ⟨input,src⟩:=parsed x
      obtain ⟨F,img,⟨w,model⟩,consensus⟩:=forced _ input src
      apply Bool.eq_iff_iff.mpr
      change (!(L x))=true ↔ binarySATLanguage (pinAt tag false (f (g x)))=true
      rw [HistoryCNF.binarySATLanguage_correct,pinAt_iff img,same]
      simp only [Bool.not_eq_true']
      exact ⟨fun no=>⟨w,model,(consensus w model).trans no⟩,
        fun ⟨a,ha,bit⟩=>(consensus a ha).symm.trans bit⟩
    exact word ▸ sat_preimage _ records
  intro L
  exact ⟨close L,fun h=>by simpa only [OptimalCertificates.twice] using close (complement L) h⟩

end PhysicalPnp.TotalWitnessBit
