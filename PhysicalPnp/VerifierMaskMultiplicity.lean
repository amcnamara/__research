import PhysicalPnp.VerifierMaskSlots

/-! One clause containing k copies of the same positive literal. Every
nonempty set of selected occurrences is a distinct accepting mask. -/
namespace PhysicalPnp.VerifierMaskMultiplicity

open VerifierMaskSlots (slots next masks candidates)
open BinarySATGrammar (State selected Consistent)
open BinarySATVerifier (accepts scan)

private def rows : ℕ → Word
  | 0 => [false,false]
  | k+1 => true::true::false::rows k

def file (k : ℕ) : Word := true::rows k

private def marked : Word → Word
  | [] => [false,false]
  | b::bs => false::b::false::marked bs

def mask (bs : Word) : Word := false::marked bs

theorem length_file (k : ℕ) : (file k).length=3*k+3 := by
  have h : (rows k).length=3*k+2 := by induction k <;> simp_all [rows]; omega
  simp [file,h]

private theorem mark_length (bs : Word) : (marked bs).length=(rows bs.length).length := by
  induction bs <;> simp_all [marked,rows]

private theorem check_rows (bs : Word) (h : Bool) : scan (.clause h) (rows bs.length) (marked bs) =
    if h || bs.any id then .done else .bad := by
  induction bs generalizing h with
  | nil => cases h <;> rfl
  | cons b bs ih =>
    change scan (.clause (h || b)) (rows bs.length) (marked bs)=_
    simp [ih,Bool.or_assoc]

private theorem signs (bs : Word) (l : ℕ × Bool) (member : l∈selected (rows bs.length) (marked bs)) : l.2=true := by
  induction bs with
  | nil => simp [rows,marked,selected] at member
  | cons b bs ih =>
    cases b <;> simp [rows,marked,selected] at member
    · exact ih member
    · rcases member with rfl | m
      · rfl
      · exact ih m

theorem checked_mask (bs : Word) : accepts (file bs.length) (mask bs)=bs.any id := by
  have consistent : Consistent (selected (file bs.length) (mask bs)) := by
    intro a ha b hb _
    exact (signs bs a ha).trans (signs bs b hb).symm
  apply Bool.eq_iff_iff.mpr
  rw [BinarySATMembership.accepts_iff]
  have len : (mask bs).length=(file bs.length).length := by simp [mask,file,mark_length]
  have grammar : BinarySATGrammar.valid (file bs.length) (mask bs)=bs.any id := by
    change decide (scan (.clause false) (rows bs.length) (marked bs)=.done)=_
    rw [check_rows]
    cases bs.any id <;> rfl
  simp [consistent,len,grammar]

private def flags : ℕ → List Word
  | 0 => [[]]
  | k+1 => (flags k).map (false :: ·) ++ (flags k).map (true :: ·)

private theorem flags_length (k : ℕ) : (flags k).length=2^k := by
  induction k <;> simp_all [flags,pow_succ]; omega

private theorem widths (k : ℕ) (bs : Word) (mem : bs∈flags k) : bs.length=k := by
  induction k generalizing bs with
  | zero => simp [flags] at mem; simp [mem]
  | succ k ih =>
    rcases (by simpa [flags] using mem : (∃w∈flags k,false::w=bs) ∨ (∃w∈flags k,true::w=bs)) with ⟨w,h,rfl⟩|⟨w,h,rfl⟩ <;> simp [ih w h]

private theorem all_masks (k : ℕ) : masks (slots .top (file k))=(flags k).map mask := by
  have inner : masks (slots .clause (rows k))=(flags k).map marked := by
    induction k with
    | zero => rfl
    | succ k ih => simp [rows,slots,next,masks,flags,ih,List.map_map,Function.comp_def,marked]
  simp [file,slots,next,masks,inner,List.map_map,Function.comp_def,mask]

private theorem nonempty_count (k : ℕ) : ((flags k).filter (fun bs=>bs.any id)).length+1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [flags,List.filter_append,List.filter_map,List.length_append,List.length_map]
    simpa [Function.comp_def,flags_length,pow_succ] using (show
      ((flags k).filter (fun bs=>bs.any id)).length+(flags k).length+1=2^(k+1) by rw [flags_length,pow_succ]; omega)

/-- There are 2^k-1 different accepting preparations for this exact (3k+3)-bit file. -/
theorem count_file (k : ℕ) : (candidates (file k)).length+1=2^k := by
  simp only [candidates,all_masks,List.filter_map,List.length_map]
  have eq : (flags k).filter (accepts (file k) ∘ mask)=(flags k).filter (fun bs=>bs.any id) := by
    apply List.filter_congr
    intro bs mem
    rw [Function.comp_apply,←widths k bs mem,checked_mask]
  rw [eq,nonempty_count]

/-- On every nonempty member the all-selected pattern is a directly computable witness. -/
theorem all_selected (k : ℕ) : accepts (file (k+1)) (mask (List.replicate (k+1) true))=true := by
  have h := checked_mask (List.replicate (k+1) true)
  simpa [List.replicate_succ] using h

end PhysicalPnp.VerifierMaskMultiplicity
