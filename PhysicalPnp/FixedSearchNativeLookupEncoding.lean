import PhysicalPnp.FixedSearchNativeLookupControl

/-! A uniform binary spelling for instruction matrices of arbitrary finite
shape. Both zero-based addresses are unary. Row, entry and payload presence
are indicated by a true marker, and a false marker terminates each list. -/
namespace PhysicalPnp.FixedSearchNativeLookup

abbrev Matrix := List (List Word)

def tally : ℕ → Word → Word
  | 0,tail => false::tail
  | n+1,tail => true::tally n tail

def framed (emit : A → Word → Word) : List A → Word → Word
  | [],tail => false::tail
  | a::as,tail => true::emit a (framed emit as tail)

def field := framed (A:=Bool) List.cons
def rowBits := framed field
def matrix := framed rowBits

def request (m : Matrix) (r c : ℕ) := tally r (tally c (matrix m []))

def select (m : Matrix) (r c : ℕ) : Option Word := m[r]?.bind (fun row=>row[c]?)

def report : Option Word → Bool × Word
  | none => (false,[])
  | some w => (true,w)

@[simp] theorem tally_length (n : ℕ) (tail : Word) : (tally n tail).length=n+1+tail.length := by
  induction n with
  | zero => simp [tally,Nat.add_comm]
  | succ n ih => simp [tally,ih]; omega

@[simp] theorem field_length (w tail : Word) : (field w tail).length=2*w.length+1+tail.length := by
  induction w with
  | nil => simp [field,framed,Nat.add_comm]
  | cons b w ih => change (field w tail).length+2=_; rw [ih]; simp; omega

def rowSize (r : List Word) := 1+(r.map (fun w=>2+2*w.length)).sum

def matrixSize (m : Matrix) := 1+(m.map (fun r=>1+rowSize r)).sum

private theorem row_length (r : List Word) (tail : Word) : (rowBits r tail).length=rowSize r+tail.length := by
  induction r with
  | nil => simp [rowBits,framed,rowSize,Nat.add_comm]
  | cons w r ih =>
    change (field w (rowBits r tail)).length+1=_
    rw [field_length,ih]
    simp [rowSize]; omega

private theorem matrix_length (m : Matrix) (tail : Word) : (matrix m tail).length=matrixSize m+tail.length := by
  induction m with
  | nil => simp [matrix,framed,matrixSize,Nat.add_comm]
  | cons r m ih =>
    change (rowBits r (matrix m tail)).length+1=_
    rw [row_length,ih]
    simp [matrixSize]; omega

theorem request_length (m : Matrix) (r c : ℕ) : (request m r c).length=r+c+2+matrixSize m := by
  simp [request,matrix_length]; omega

private theorem arg_row (i r : ℕ) (tail : Word) :
    feed (tally r tail) ⟨.rowArg,i,0,[]⟩=feed tail ⟨.colArg,i+r,0,[]⟩ := by
  induction r generalizing i with
  | zero => simp [tally,feed,op,advance]
  | succ r ih =>
    change feed (tally r tail) ⟨.rowArg,i+1,0,[]⟩=_
    rw [ih,show i+1+r=i+(r+1) by omega]

private theorem arg_col (r i c : ℕ) (tail : Word) :
    feed (tally c tail) ⟨.colArg,r,i,[]⟩=feed tail ⟨.rows,r,i+c,[]⟩ := by
  induction c generalizing i with
  | zero => simp [tally,feed,op,advance]
  | succ c ih =>
    change feed (tally c tail) ⟨.colArg,r,i+1,[]⟩=_
    rw [ih,show i+1+c=i+(c+1) by omega]

private theorem skip_field (k : Bool) (w tail : Word) (r c : ℕ) :
    feed (field w tail) ⟨.skipField k,r,c,[]⟩=feed tail ⟨if k then .skipRow else .cols,r,c,[]⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem skip_row (ws : List Word) (tail : Word) (r c : ℕ) :
    feed (rowBits ws tail) ⟨.skipRow,r,c,[]⟩=feed tail ⟨.rows,r,c,[]⟩ := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change feed (field w (rowBits ws tail)) ⟨.skipField true,r,c,[]⟩=_
    exact (skip_field true ..).trans ih

private theorem read_field (w tail saved : Word) :
    feed (field w tail) ⟨.readField,0,0,saved⟩=(true,saved.reverse++w) := by
  induction w generalizing saved with
  | nil => simp [field,framed,feed,op]
  | cons b w ih =>
    change feed (field w tail) ⟨.readField,0,0,b::saved⟩=_
    simpa [List.append_assoc] using ih (b::saved)

private theorem read_row (ws : List Word) (tail : Word) (c : ℕ) :
    feed (rowBits ws tail) ⟨.cols,0,c,[]⟩=report ws[c]? := by
  induction ws generalizing c with
  | nil => simp [rowBits,framed,feed,op,report]
  | cons w ws ih =>
    cases c with
    | zero => simpa [report] using read_field w (rowBits ws tail) []
    | succ c =>
      change feed (true::field w (rowBits ws tail)) _=_
      simp only [feed,op,Bool.not_true,Bool.false_eq_true,if_false,Nat.zero_lt_succ,decide_true,if_true,advance,Nat.add_sub_cancel]
      exact (skip_field false ..).trans (ih c)

private theorem read_matrix (m : Matrix) (tail : Word) (r c : ℕ) :
    feed (matrix m tail) ⟨.rows,r,c,[]⟩=report (select m r c) := by
  induction m generalizing r with
  | nil => simp [matrix,framed,feed,op,report,select]
  | cons ws m ih =>
    cases r with
    | zero => exact read_row ws (matrix m tail) c
    | succ r =>
      change feed (true::rowBits ws (matrix m tail)) _=_
      simp only [feed,op,Bool.not_true,Bool.false_eq_true,if_false,Nat.zero_lt_succ,decide_true,if_true,advance,Nat.add_sub_cancel]
      exact (skip_row ..).trans (ih r)

/-- Valid and absent addresses are distinguished even when the stored word is empty. -/
theorem scan_request (m : Matrix) (r c : ℕ) : scan (request m r c)=report (select m r c) := by
  unfold scan start request
  rw [arg_row,arg_col,Nat.zero_add,Nat.zero_add,read_matrix]

end PhysicalPnp.FixedSearchNativeLookup
