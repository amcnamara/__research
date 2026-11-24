import PhysicalPnp.VerifierSparseMaskProgram

/-! Each mask is laid out beside the original file for the unchanged verifier.
The controller's other registers preserve all choices across a verifier call. -/
namespace PhysicalPnp.VerifierSparseMask
open OracleCertificateEnumeration (Reg row edits bit blank delim top_row edit_row keeps drops pushes puts)
open OracleCertificateEnumeration.Parallel
open OracleCertificateEnumeration.Stack (Bank)

macro "sparse_step" : tactic =>
  `(tactic | (apply Runs.one; simp [OracleCertificateEnumeration.Parallel.next,graph,bank,edits,bit]))

private theorem reverse_input (D : Machine) (todo seen : Word) :
    Runs D (.inl .reverse) (bank todo [] seen [] [] []) (todo.length+1) (.inl (.label .top))
      (bank [] [] (todo.reverse++seen) [] [] []) := by
  induction todo generalizing seen with
  | nil=>simp; sparse_step
  | cons b todo ih=>
    have one : Runs D (.inl .reverse) (bank (b::todo) [] seen [] [] []) 1 (.inl .reverse)
        (bank todo [] (b::seen) [] [] []) := by sparse_step
    simpa [List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using one.join (ih (b::seen))

private theorem label_input (D : Machine) (m : VerifierMaskSlots.Phase) (old x : Word) (ds : List Digit) :
    Runs D (.inl (.label m)) (bank old ds x [] [] []) (x.length+1) (.inl .maskCopy)
      (bank (x.reverse++old) ((packed (VerifierMaskSlots.slots m x) 0).reverse++ds) [] [] [] []) := by
  induction x generalizing old ds m with
  | nil=>simp [VerifierMaskSlots.slots,packed]; sparse_step
  | cons b x ih=>
    let d : Digit:=if m=.sign then some false else none
    have one : Runs D (.inl (.label m)) (bank old ds (b::x) [] [] []) 1
        (.inl (.label (VerifierMaskSlots.next m b))) (bank (b::old) (d::ds) x [] [] []) := by sparse_step; rfl
    have more:=one.join (ih (VerifierMaskSlots.next m b) (b::old) (d::ds))
    by_cases h : m=.sign <;>
      simpa [VerifierMaskSlots.slots,h,packed,List.append_assoc,d,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using more

theorem load (D : Machine) (x : Word) :
    Runs D (.inl .reverse) (bank x.reverse [] [] [] [] []) (2*x.length+2) (.inl .maskCopy)
      (bank x.reverse (packed (slots x) 0).reverse [] [] [] []) := by
  have one:=reverse_input D x.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at one
  have path:=one.join (label_input D .top [] x [])
  exact (by simpa [slots,Nat.mul_comm,Nat.mul_two,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using path)

private theorem copy_mask (D : Machine) (x : Word) (ds already : List Digit) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .maskCopy) (bank x ds [] already [] r) (ds.length+1) (.inl .fileCopy)
      (bank x [] [] (ds.reverse++already) [] (delim::((ds.reverse.map (fun u=>bit (flag u)))++r))) := by
  induction ds generalizing already r with
  | nil=>simp; sparse_step
  | cons d ds ih=>
    have one : Runs D (.inl .maskCopy) (bank x (d::ds) [] already [] r) 1 (.inl .maskCopy)
        (bank x ds [] (d::already) [] (bit (flag d)::r)) := by sparse_step
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using one.join (ih (d::already) (bit (flag d)::r))

private theorem copy_file (D : Machine) (todo done : Word) (ds : List Digit) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .fileCopy) (bank todo [] done ds [] r) (todo.length+1) (.inl (.simulate 0))
      (bank [] [] (todo.reverse++done) ds [] (todo.reverse.map bit++r)) := by
  induction todo generalizing done r with
  | nil=>simp; sparse_step
  | cons b todo ih=>
    have one : Runs D (.inl .fileCopy) (bank (b::todo) [] done ds [] r) 1 (.inl .fileCopy)
        (bank todo [] (b::done) ds [] (bit b::r)) := by sparse_step
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using one.join (ih (b::done) (bit b::r))

def tape (x w : Word) : List (Symbol a) := x.map bit ++ delim::w.map bit

theorem prepare (D : Machine) (x : Word) (ds : List Digit) :
    Runs D (.inl .maskCopy) (bank x.reverse ds.reverse [] [] [] []) (x.length+ds.length+2)
      (.inl (.simulate 0)) (bank [] [] x ds [] (tape x (ds.map flag))) := by
  have one:=copy_mask D x.reverse ds.reverse [] []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at one
  have p:=one.join (copy_file D x.reverse [] ds _)
  simpa [tape,List.map_map,Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem advance (D : Machine) (x raw : Word) (ds digits : List Digit) (fit : ds.length=x.length) (carry : Bool) :
    Runs D (.inl (.advance carry)) (bank raw digits x ds [] []) (x.length+1)
      (.inl (.handoff (increment carry ds).1))
      (bank (x.reverse++raw) ((increment carry ds).2.reverse++digits) [] [] [] []) := by
  induction ds generalizing raw digits x carry with
  | nil=>
    obtain rfl : x=[] := List.length_eq_zero_iff.mp fit.symm
    simp [increment]; sparse_step
  | cons d ds ih=>
    cases x with
    | nil=>simp at fit
    | cons v x=>
      obtain fit':ds.length=x.length:=by simpa using fit
      have one : Runs D (.inl (.advance carry)) (bank raw digits (v::x) (d::ds) [] []) 1
          (.inl (.advance (add carry d).1)) (bank (v::raw) ((add carry d).2::digits) x ds [] []) := by
        sparse_step
      have more:=one.join (ih x (v::raw) ((add carry d).2::digits) fit' (add carry d).1)
      simpa [increment,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using more

def readMark : Symbol a→Mark := Sum.elim id (fun _=>.blank)
def Spells (a : Bank Reg (Symbol z)) (s : Word) :=
  (a .unary).reverse.map readMark=s.map Mark.bit++[.delimiter]

theorem report (D : Machine) (x : Word) (ds : List Digit) (out : Word) (l r : List (Symbol D.workSymbols)) :
    ∃ endBank, Runs D (.inl .report) (bank [] (out.map some) x ds l r) (ds.length+1)
      (.inr true) endBank ∧ Spells endBank (out.reverse++ds.map flag) := by
  induction ds generalizing out with
  | nil=>
    let dest : Bank Reg (Symbol D.workSymbols):=row [] (delim::out.map bit) (x.map bit) [] l r
    refine ⟨dest,?_,?_⟩
    · apply Runs.one
      simp [next,graph,bank,edits,dest,List.map_map,Function.comp_def,digit]
    · simp [Spells,dest,readMark,bit,delim,List.map_map,Function.comp_def,List.map_reverse]
  | cons d ds ih=>
    have one : Runs D (.inl .report) (bank [] (out.map some) x (d::ds) l r) 1
        (.inl .report) (bank [] ((flag d::out).map some) x ds l r) := by sparse_step; rfl
    obtain ⟨endBank,path,printed⟩:=ih (flag d::out)
    exact ⟨endBank,(one.join path).mono (by simp; omega),by simpa [List.append_assoc] using printed⟩

theorem erase (D : Machine) (x : Word) (ds : List Digit) :
    ∃ endBank, Runs D (.inl .erase) (bank x ds [] [] [] []) (ds.length+1) (.inr false) endBank ∧
      Spells endBank [] := by
  induction ds with
  | nil=>
    let dest : Bank Reg (Symbol D.workSymbols):=row (x.map bit) [delim] [] [] [] []
    exact ⟨dest,by apply Runs.one; simp [next,graph,bank,edits,dest],rfl⟩
  | cons d ds ih=>
    have one : Runs D (.inl .erase) (bank x (d::ds) [] [] [] []) 1 (.inl .erase) (bank x ds [] [] [] []) := by
      sparse_step
    obtain ⟨endBank,path,printed⟩:=ih
    exact ⟨endBank,(one.join path).mono (by simp; omega),printed⟩

end PhysicalPnp.VerifierSparseMask
