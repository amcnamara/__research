import PhysicalPnp.OracleCertificateEnumerationProgram

/-! Preserve the unary input and the current binary word while building
the ordinary checker's exact original input-and-certificate tape. -/
namespace PhysicalPnp.OracleCertificateEnumeration

open Parallel

macro "move_one" : tactic =>
  `(tactic | (apply Runs.one; simp [next,graph,bank,edits,bit,List.replicate_succ]))

private theorem reverse_count (D : Machine) (n : ℕ) (s tmp : Word) :
    Runs D (.inl .prep) (bank [] n s tmp [] []) (s.length+1)
      (.inl .duplicate) (bank [] n [] (s.reverse++tmp) [] []) := by
  induction s generalizing tmp with
  | nil => simp; move_one
  | cons a s ih =>
    have first : Runs D (.inl .prep) (bank [] n (a::s) tmp [] []) 1
        (.inl .prep) (bank [] n s (a::tmp) [] []) := by move_one
    simpa [List.append_assoc,Nat.add_comm,Nat.add_assoc] using first.join (ih (a::tmp))

private theorem duplicate (D : Machine) (n : ℕ) (s tmp : Word) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .duplicate) (bank [] n s tmp [] r) (tmp.length+1)
      (.inl .zeros) (bank [] n (tmp.reverse++s) [] [] (delim::(tmp.reverse.map bit++r))) := by
  induction tmp generalizing s r with
  | nil => simp; move_one
  | cons a tmp ih =>
    have first : Runs D (.inl .duplicate) (bank [] n s (a::tmp) [] r) 1
        (.inl .duplicate) (bank [] n (a::s) tmp [] (bit a::r)) := by move_one
    simpa [List.append_assoc,Nat.add_comm,Nat.add_assoc] using first.join (ih (a::s) (bit a::r))

private theorem copy_unary (D : Machine) (n : ℕ) (s tmp : Word) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .zeros) (bank [] n s tmp [] r) (n+1)
      (.inl .zeroBack) (bank [] 0 s (List.replicate n false++tmp) [] (List.replicate n (bit false)++r)) := by
  induction n generalizing tmp r with
  | zero => simp; move_one
  | succ n ih =>
    have first : Runs D (.inl .zeros) (bank [] (n+1) s tmp [] r) 1
        (.inl .zeros) (bank [] n s (false::tmp) [] (bit false::r)) := by move_one
    simpa [List.replicate_succ',List.append_assoc,Nat.add_comm,Nat.add_assoc] using
      first.join (ih (false::tmp) (bit false::r))

private theorem put_unary (D : Machine) (n k : ℕ) (s : Word) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .zeroBack) (bank [] n s (List.replicate k false) [] r) (k+1)
      (.inl (.simulate 0)) (bank [] (n+k) s [] [] r) := by
  induction k generalizing n with
  | zero => simp; move_one
  | succ k ih =>
    have first : Runs D (.inl .zeroBack) (bank [] n s (List.replicate (k+1) false) [] r) 1
        (.inl .zeroBack) (bank [] (n+1) s (List.replicate k false) [] r) := by
      rw [List.replicate_succ]; move_one
    simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using first.join (ih (n+1))

def initialTape (n : ℕ) (s : Word) : List (Symbol a) := List.replicate n (bit false) ++ delim :: s.map bit

theorem prepare (D : Machine) (n : ℕ) (s : Word) :
    Runs D (.inl .prep) (bank [] n s [] [] []) (2*(s.length+n)+4)
      (.inl (.simulate 0)) (bank [] n s [] [] (initialTape n s)) := by
  have one := reverse_count D n s []
  have two := duplicate D n [] s.reverse []
  have three := copy_unary D n s [] (delim::s.map bit)
  have four := put_unary D 0 n s (initialTape n s)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Nat.zero_add] at one two three four
  apply (((one.join two).join three).join four).mono
  omega

end PhysicalPnp.OracleCertificateEnumeration
