import PhysicalPnp.VerifierMaskEntropy
import PhysicalPnp.VerifierMaskSlotWriter

/-! Two equivalent one-variable formulas of identical bit length. The same
linear native preparation finds a witness for each, with exponentially
different numbers of compatible private inputs for the same observed bit. -/
namespace PhysicalPnp.VerifierMaskMatched

open VerifierMaskSlots (slots next masks candidates mem_iff)
open VerifierMaskMultiplicity (file mask)
open VerifierProjectionLine (Fiber read)
open BinarySATVerifier (accepts scan)
open BinarySATGrammar (selected Consistent)
open private flags widths marked rows from PhysicalPnp.VerifierMaskMultiplicity

/-- Each clause contains the same single positive literal with zero name digits. -/
def units : ℕ → Word
  | 0 => [false]
  | k+1 => true::true::true::false::false::units k

private def singles : Word → Word
  | [] => [false]
  | b::bs => false::false::b::false::false::singles bs

theorem units_length (k : ℕ) : (units k).length=5*k+1 := by induction k <;> simp_all [units]; omega

private theorem singles_length (bs : Word) : (singles bs).length=(units bs.length).length := by
  induction bs <;> simp_all [singles,units]

private theorem scan_bad (x w : Word) : scan .bad x w=.bad := by
  induction x generalizing w with
  | nil => rfl
  | cons b x ih => cases w with | nil => rfl | cons f w => exact ih w

private theorem grammar (bs : Word) : scan .top (units bs.length) (singles bs) =
    if bs.all id then .done else .bad := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b with | false => exact scan_bad .. | true => exact ih

private theorem signs (bs : Word) (l : ℕ×Bool) (h : l∈selected (units bs.length) (singles bs)) : l.2=true := by
  induction bs with
  | nil => simp [units,singles,selected] at h
  | cons b bs ih =>
    cases b <;> simp [units,singles,selected] at h
    · exact ih h
    · rcases h with rfl|mem
      · rfl
      · exact ih mem

private theorem checked (bs : Word) : accepts (units bs.length) (singles bs)=bs.all id := by
  have ok : Consistent (selected (units bs.length) (singles bs)) := by
    intro a ha b hb _; exact (signs bs a ha).trans (signs bs b hb).symm
  apply Bool.eq_iff_iff.mpr
  rw [BinarySATMembership.accepts_iff]
  have valid : BinarySATGrammar.valid (units bs.length) (singles bs)=bs.all id := by
    change decide (scan .top _ _=.done)=_
    rw [grammar]; cases bs.all id <;> rfl
  simp [ok,valid,singles_length]

private theorem shapes (k : ℕ) : masks (slots .top (units k))=(flags k).map singles := by
  induction k with
  | zero => rfl
  | succ k ih => simp [units,slots,next,masks,flags,ih,List.map_map,Function.comp_def,singles]

private theorem only (k : ℕ) (w : Word) : accepts (units k) w=true ↔ w=singles (List.replicate k true) := by
  constructor
  · intro hit
    have inside := (List.mem_filter.mp ((mem_iff _ _).mpr hit)).1
    rw [shapes] at inside
    obtain ⟨bs,mem,rfl⟩ := List.mem_map.mp inside
    have len := widths _ _ mem
    rw [←len,checked] at hit
    exact congrArg singles (List.eq_replicate_iff.mpr ⟨len,by simpa [List.all_eq_true] using hit⟩)
  · rintro rfl
    have h := checked (List.replicate k true)
    simpa using h

private theorem single_fiber (k : ℕ) : Nat.card (Fiber (units k) true)=1 := by
  have eq : (candidates (units k)).toFinset={singles (List.replicate k true)} := by
    ext w
    simp [mem_iff,only]
  rw [VerifierMaskEntropy.card_fiber,←List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup _),eq]
  exact Finset.card_singleton _

private theorem wide_slots (k : ℕ) : slots .top (file k)=mask (List.replicate k true) := by
  have eq : slots .clause (rows k)=marked (List.replicate k true) := by induction k <;> simp_all [rows,marked,slots,next,List.replicate_succ]
  simp [file,mask,slots,next,eq]

private theorem unit_slots (k : ℕ) : slots .top (units k)=singles (List.replicate k true) := by
  induction k <;> simp_all [units,singles,slots,next,List.replicate_succ]

private def positive : BinarySATRaw.Literal := ([],true)

private theorem wide_code (k : ℕ) : file k=BinarySATRaw.code [List.replicate k positive] := by
  have body : rows k=BinarySATRaw.clauseCode (List.replicate k positive)++[false] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true::true::false::rows k=true::true::false::(BinarySATRaw.clauseCode (List.replicate k positive)++[false])
      rw [ih]
  exact congrArg (true :: ·) body

private theorem unit_code (k : ℕ) : units k=BinarySATRaw.code (List.replicate k [positive]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change true::true::true::false::false::units k=true::true::true::false::false::BinarySATRaw.code (List.replicate k [positive])
    rw [ih]

/-- Parsing either nonempty family yields the very same Boolean function of the assignment. -/
theorem same_function (i j : ℕ) : ∃s t, HistoryCNF.parse (units (i+1))=some s ∧
    HistoryCNF.parse (file (j+1))=some t ∧ ∀a : ℕ→Bool, s.eval a=a 0 ∧ t.eval a=a 0 := by
  rw [unit_code,wide_code,BinarySATRaw.parse_code,BinarySATRaw.parse_code]
  refine ⟨_,_,rfl,rfl,fun a=>?_⟩
  cases h : a 0 <;>
    simp [BinarySATRaw.meaning,BinarySATRaw.value,positive,Std.Sat.CNF.eval,Std.Sat.CNF.Clause.eval,
      List.replicate_succ,h]

/-- The count differs on the same-length pair, while one fixed raw scan inverts
both accepting readings. Its single-head running time is exactly 2L+3. -/
theorem matched (j : ℕ) :
    let small := units (3*j+1)
    let large := file (5*j+1)
    small.length=15*j+6 ∧ large.length=15*j+6 ∧
    Nat.card (Fiber small true)=1 ∧ Nat.card (Fiber large true)+1=2^(5*j+1) ∧
    read small (slots .top small)=true ∧ read large (slots .top large)=true := by
  dsimp only
  refine ⟨?_,?_,single_fiber _,VerifierMaskEntropy.repeated _,?_,?_⟩
  · rw [units_length]; ring
  · rw [VerifierMaskMultiplicity.length_file]; ring
  · rw [VerifierProjectionLine.read_eq _ _ (by simp),only,unit_slots]
  · rw [VerifierProjectionLine.read_eq _ _ (by simp),wide_slots]
    exact VerifierMaskMultiplicity.all_selected _

end PhysicalPnp.VerifierMaskMatched
