import PhysicalPnp.OraclePhysicalSeparation

/-! A linear directory for a sparse addressed binary memory. The length-n
record has one presence bit and n address bits. An empty slice carries n
zero padding bits. No lengths or separators are stored. -/

namespace PhysicalPnp.OracleDirectory

open OraclePhysical (Oracle Sparse slice words)

def addresses : ℕ→List Word
  | 0=>[[]]
  | n+1=>(addresses n).map (false::·) ++ (addresses n).map (true::·)

theorem mem_addresses (w : Word) (n : ℕ) : w∈addresses n ↔ w.length=n := by
  induction n generalizing w with
  | zero=>simp [addresses]
  | succ n ih=>cases w with
    | nil=>simp [addresses]
    | cons b ws=>cases b <;> simp [addresses,ih]

theorem addresses_length (n : ℕ) : (addresses n).length=2^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [addresses,ih,pow_succ,Nat.mul_two]

def selected (A : Oracle) (n : ℕ) := (addresses n).find? A

private theorem selected_length {A : Oracle} {n : ℕ} {w : Word} (got : selected A n=some w) :
    w.length=n := (mem_addresses w n).mp (List.mem_of_find?_eq_some got)

theorem selected_flag (A : Oracle) (n : ℕ) : (selected A n).isSome=slice A n := by
  cases h : selected A n with
  | some w=>exact ((OraclePhysical.slice_iff A n).2 ⟨w,selected_length h,List.find?_some h⟩).symm
  | none=>
    have miss := List.find?_eq_none.mp h
    cases hs : slice A n with
    | false=>rfl
    | true=>
      obtain ⟨w,size,on⟩ := (OraclePhysical.slice_iff A n).mp hs
      exact False.elim (miss w ((mem_addresses w n).mpr size) on)

def row (A : Oracle) (n : ℕ) : Word :=
  match selected A n with
  | some w=>true::w
  | none=>false::List.replicate n false

def offset : ℕ→ℕ
  | 0=>0
  | n+1=>offset n+(n+1)

def firstRows (A : Oracle) : ℕ→Word
  | 0=>[]
  | n+1=>firstRows A n++row A n

def file (A : Oracle) (N : ℕ) : Word := firstRows A (N+1)

theorem offset_twice (n : ℕ) : 2*offset n=n*(n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [offset,Nat.mul_add,ih]; ring

theorem row_length (A : Oracle) (n : ℕ) : (row A n).length=n+1 := by
  cases h : selected A n with
  | none=>simp [row,h]
  | some w=>simp [row,h,selected_length h]

theorem firstRows_length (A : Oracle) (k : ℕ) : (firstRows A k).length=offset k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [firstRows,row_length,ih,offset]

theorem file_length (A : Oracle) (N : ℕ) : (file A N).length=(N+1)*(N+2)/2 := by
  have h := offset_twice (N+1)
  change (firstRows A (N+1)).length=_
  rw [firstRows_length,←h]
  omega

private theorem segment (A : Oracle) (n k : ℕ) (inside : n<k) :
    ∃ tail,firstRows A k=firstRows A n++(row A n++tail) := by
  induction k with
  | zero=>omega
  | succ k ih=>
    by_cases eq : k=n
    · subst k; exact ⟨[],by simp [firstRows]⟩
    · obtain ⟨t,h⟩ := ih (by omega)
      exact ⟨t++row A k,by rw [firstRows,h]; simp [List.append_assoc]⟩

theorem directory_row (A : Oracle) (N n : ℕ) (inside : n≤N) :
    ∃tail,(file A N).drop (offset n)=row A n++tail := by
  obtain ⟨t,ht⟩ := segment A n (N+1) (by omega)
  exact ⟨t,by rw [file,ht,←firstRows_length A n]; simp⟩

theorem flag_at (A : Oracle) (N n : ℕ) (inside : n≤N) :
    (file A N)[offset n]?=some (slice A n) := by
  obtain ⟨t,h⟩ := directory_row A N n inside
  rw [←List.head?_drop,h,←selected_flag]
  cases z : selected A n <;> simp [row,z]

/-- Check the flag and the exact stored address, allowing a marked all-zero
address to be distinguished from missing data. -/
def membership (data w : Word) : Bool :=
  let field := data.drop (offset w.length)
  field.head?.getD false && (field.tail.take w.length == w)

theorem membership_correct (A : Oracle) (sparse : Sparse A) (N : ℕ) (w : Word) (inside : w.length≤N) :
    membership (file A N) w=A w := by
  obtain ⟨t,h⟩ := directory_row A N w.length inside
  cases s : selected A w.length with
  | none=>
    have off := List.find?_eq_none.mp s w ((mem_addresses ..).2 rfl)
    simpa [membership,h,row,s] using Bool.eq_false_of_not_eq_true off |>.symm
  | some v=>
    have len := selected_length s
    have on : A v=true := List.find?_some s
    have flag : (v==w)=A w := by
      by_cases same : v=w
      · subst v; simp [on]
      · cases ans : A w with
        | false=>simp [same]
        | true=>exact False.elim (same (sparse v w len on ans))
    have keep : (v++t).take w.length=v := by rw [←len]; simp
    simpa only [membership,h,row,s,List.cons_append,List.head?_cons,Option.getD_some,
      Bool.true_and,List.tail_cons,keep] using flag

end PhysicalPnp.OracleDirectory
