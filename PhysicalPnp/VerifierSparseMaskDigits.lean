import PhysicalPnp.VerifierMaskSlots
import Mathlib.Data.Nat.Size

/-! A little-endian counter embedded at the finitely many sign positions
of a raw SAT word. All other tape cells expand to zero in the full mask. -/
namespace PhysicalPnp.VerifierSparseMask

abbrev Digit := Option Bool

def flag (d : Digit) := d.getD false

def packed : Word→ℕ→List Digit
  | [],_ => []
  | false::s,j => none::packed s j
  | true::s,j => some (decide (j%2=1))::packed s (j/2)

def bump : List Digit→Option (List Digit)
  | [] => none
  | none::ds => (bump ds).map (none::·)
  | some false::ds => some (some true::ds)
  | some true::ds => (bump ds).map (some false::·)

@[simp] theorem packed_length (s : Word) (j : ℕ) : (packed s j).length=s.length := by
  induction s generalizing j with
  | nil => rfl
  | cons b s ih => cases b <;> simp [packed,ih]

theorem bump_packed (s : Word) (j : ℕ) (bound : j<2^(s.count true)) :
    bump (packed s j)=if j+1<2^(s.count true) then some (packed s (j+1)) else none := by
  induction s generalizing j with
  | nil => simp at bound; subst j; decide
  | cons b s ih =>
    cases b with
    | false =>
      simpa [packed,bump,List.count_cons,apply_ite] using
        congrArg (Option.map (none::·)) (ih j (by simpa [List.count_cons] using bound))
    | true =>
      let m:=2^(s.count true)
      have fit : j<2*m := by simpa [m,List.count_cons,pow_succ,Nat.mul_comm] using bound
      have evenOr : j%2=0 ∨ j%2=1 := by omega
      rcases evenOr with e|e
      · have odd : (j+1)%2=1 := by omega
        have more : j+1<2*m := by omega
        simp [packed,bump,List.count_cons,pow_succ,Nat.mul_comm,e,odd,m,show j+1<2*2^(s.count true) from more,
          show (j+1)/2=j/2 by omega]
      · have even : (j+1)%2=0 := by omega
        have half : j/2<m := by omega
        have succHalf : (j+1)/2=j/2+1 := by omega
        have inside : j/2+1<m ↔ j+1<2*m := by omega
        have cut:=ih (j/2) half
        by_cases last : j+1<2*m
        · have small:=inside.mpr last
          simp [m] at small last
          simp [packed,bump,List.count_cons,pow_succ,Nat.mul_comm,e,even,succHalf,cut,small,last]
        · have big : ¬j/2+1<m := fun h=>last (inside.mp h)
          simp [m] at big last
          simp [packed,bump,List.count_cons,pow_succ,Nat.mul_comm,e,even,cut,not_lt.mpr big,not_lt.mpr last]

def mask (s : Word) (j : ℕ) := (packed s j).map flag

/-- Every full mask supported on the public slots is reached by this counter. -/
theorem cover (s w : Word) (mem : w∈VerifierMaskSlots.masks s) :
    ∃j<2^(s.count true), mask s j=w := by
  induction s generalizing w with
  | nil =>
    have eq : w=[] := by simpa [VerifierMaskSlots.masks] using mem
    exact ⟨0,by decide,eq.symm⟩
  | cons b s ih =>
    cases b with
    | false =>
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp mem
      obtain ⟨j,bound,eq⟩:=ih v hv
      exact ⟨j,by simpa [List.count_cons] using bound,by simp [mask,packed,flag] at *; exact eq⟩
    | true =>
      rcases List.mem_append.mp mem with neg|pos
      · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp neg
        obtain ⟨j,bound,eq⟩:=ih v hv
        refine ⟨2*j,by simp [List.count_cons,pow_succ]; omega,?_⟩
        simpa [mask,packed,flag] using eq
      · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp pos
        obtain ⟨j,bound,eq⟩:=ih v hv
        refine ⟨2*j+1,by simp [List.count_cons,pow_succ]; omega,?_⟩
        simp only [mask,packed,List.map_cons,flag,show (2*j+1)%2=1 by omega,
          decide_true,Option.getD_some,show (2*j+1)/2=j by omega]
        exact congrArg (true::·) eq

def slots (x : Word) := VerifierMaskSlots.slots .top x
def count (x : Word) := (slots x).count true

def first (x : Word) (s : Word) (j : ℕ) : ℕ→Option Word
  | 0=>none
  | k+1=>if BinarySATVerifier.accepts x (mask s j) then some (mask s j) else first x s (j+1) k

def result (x : Word) := first x (slots x) 0 (2^(count x))

theorem first_sound (x s : Word) (j k : ℕ) (w : Word) (got : first x s j k=some w) :
    BinarySATVerifier.accepts x w=true := by
  induction k generalizing j with
  | zero => contradiction
  | succ k ih =>
    simp only [first] at got
    split at got
    · cases got; assumption
    · exact ih _ got

theorem first_some (x s : Word) (j k : ℕ) :
    (first x s j k).isSome=true ↔ ∃i,j≤i ∧ i<j+k ∧ BinarySATVerifier.accepts x (mask s i)=true := by
  induction k generalizing j with
  | zero => simp [first]; omega
  | succ k ih =>
    rw [first]
    split
    · exact ⟨fun _=>⟨j,le_rfl,by omega,by assumption⟩,fun _=>rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨i,lo,hi,yes⟩; exact ⟨i,by omega,by omega,yes⟩
      · rintro ⟨i,lo,hi,yes⟩
        have ne : i≠j := by rintro rfl; contradiction
        exact ⟨i,by omega,by omega,yes⟩

theorem result_sat (x : Word) : (result x).isSome=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  rw [result,first_some,BinarySATGrammar.sat_iff]
  constructor
  · rintro ⟨i,_,_,hit⟩
    exact ⟨_,(BinarySATMembership.accepts_iff ..).mp hit⟩
  · rintro ⟨w,len,v,c⟩
    have yes:=(BinarySATMembership.accepts_iff x w).mpr ⟨len,v,c⟩
    have contained:=(List.mem_filter.mp ((VerifierMaskSlots.mem_iff x w).mpr yes)).1
    obtain ⟨j,fit,same⟩:=cover _ _ contained
    exact ⟨j,Nat.zero_le _,by simpa [count] using fit,by simpa only [slots,same] using yes⟩

end PhysicalPnp.VerifierSparseMask
