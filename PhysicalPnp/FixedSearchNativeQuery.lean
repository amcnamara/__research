import PhysicalPnp.FixedSearchNativeProgram

/-! Build the exact trial query on the decider's right-hand tape, preserving
both the input file and all preceding branch choices. -/
namespace PhysicalPnp.FixedSearchNative

open OracleCertificateEnumeration (bank bit delim)
open OracleCertificateEnumeration.Parallel

private def fields (s : Word) := s.flatMap (fun b => [true,b])

private theorem fields_cons (a : Bool) (s : Word) : fields (a::s) = true::a::fields s := rfl

private theorem spelling (x p : Word) : FixedSearchPrefix.encode x p = fields p ++ false::x := by
  induction p with
  | nil => rfl
  | cons b p ih => simp only [FixedSearchPrefix.encode,ih,fields_cons,List.cons_append]

private theorem copyFile (D : Machine) (raw p tmp : Word) (n : ℕ) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .file) (bank raw n p tmp [] r) (raw.length+1)
      (.inl .fileBack) (bank [] n p (raw.reverse++tmp) [] (bit false::(raw.reverse.map bit++r))) := by
  induction raw generalizing tmp r with
  | nil => simp; prefix_tick
  | cons a raw ih =>
    have one : Runs D (.inl .file) (bank (a::raw) n p tmp [] r) 1
        (.inl .file) (bank raw n p (a::tmp) [] (bit a::r)) := by prefix_tick
    simpa [List.append_assoc,Nat.add_comm,Nat.add_assoc] using one.join (ih (a::tmp) (bit a::r))

private theorem restoreFile (D : Machine) (raw p tmp : Word) (n : ℕ) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .fileBack) (bank raw n p tmp [] r) (tmp.length+1)
      (.inl .trialMark) (bank (tmp.reverse++raw) n p [] [] (bit false::r)) := by
  induction tmp generalizing raw with
  | nil => simp; prefix_tick
  | cons a tmp ih =>
    have one : Runs D (.inl .fileBack) (bank raw n p (a::tmp) [] r) 1
        (.inl .fileBack) (bank (a::raw) n p tmp [] r) := by prefix_tick
    simpa [List.append_assoc,Nat.add_comm,Nat.add_assoc] using one.join (ih (a::raw))

private theorem copyPrefix (D : Machine) (raw p tmp : Word) (n : ℕ) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .prefixBits) (bank raw n p tmp [] r) (2*p.length+1)
      (.inl .restore) (bank raw n [] (p.reverse++tmp) [] ((fields p.reverse).map bit++r)) := by
  induction p generalizing tmp r with
  | nil => simp [fields]; prefix_tick
  | cons a p ih =>
    have one : Runs D (.inl .prefixBits) (bank raw n (a::p) tmp [] r) 1
        (.inl .marker) (bank raw n p (a::tmp) [] (bit a::r)) := by prefix_tick
    have two : Runs D (.inl .marker) (bank raw n p (a::tmp) [] (bit a::r)) 1
        (.inl .prefixBits) (bank raw n p (a::tmp) [] (bit true::bit a::r)) := by prefix_tick
    have combined := (one.join two).join (ih (a::tmp) (bit true::bit a::r))
    simpa [fields,List.append_assoc,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using combined

private theorem restorePrefix (D : Machine) (raw p tmp : Word) (n : ℕ) (r : List (Symbol D.workSymbols)) :
    Runs D (.inl .restore) (bank raw n p tmp [] r) (tmp.length+1)
      (.inl (.simulate 0)) (bank raw n (tmp.reverse++p) [] [] r) := by
  induction tmp generalizing p with
  | nil => simp; prefix_tick
  | cons a tmp ih =>
    have one : Runs D (.inl .restore) (bank raw n p (a::tmp) [] r) 1
        (.inl .restore) (bank raw n (a::p) tmp [] r) := by prefix_tick
    simpa [List.append_assoc,Nat.add_comm,Nat.add_assoc] using one.join (ih (a::p))

/-- The fresh ordinary tape ends its raw input in a genuine machine delimiter. -/
def tape (u : Word) : List (Symbol a) := u.map bit ++ [delim]

theorem prepare (D : Machine) (x p : Word) (n : ℕ) :
    Runs D (.inl .choose) (bank x.reverse (n+1) p.reverse [] [] []) (2*x.length+3*p.length+6)
      (.inl (.simulate 0)) (bank x.reverse n p.reverse [] [] (tape (FixedSearchPrefix.encode x (p++[false])))) := by
  have start : Runs D (.inl .choose) (bank x.reverse (n+1) p.reverse [] [] []) 1
      (.inl .file) (bank x.reverse n p.reverse [] [] [delim]) := by prefix_tick
  have file := copyFile D x.reverse p.reverse [] n [delim]
  have back := restoreFile D [] p.reverse x n (bit false::(x.map bit++[delim]))
  let tail : List (Symbol D.workSymbols) := bit true::bit false::bit false::(x.map bit++[delim])
  have mark : Runs D (.inl .trialMark) (bank x.reverse n p.reverse [] [] (bit false::bit false::(x.map bit++[delim]))) 1
      (.inl .prefixBits) (bank x.reverse n p.reverse [] [] tail) := by dsimp [tail]; prefix_tick
  have pre := copyPrefix D x.reverse p.reverse [] n tail
  have endp := restorePrefix D x.reverse [] p n ((fields p).map bit++tail)
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at file back pre endp
  have all := ((((start.join file).join back).join mark).join pre).join endp
  have repr : tape (a:=D.workSymbols) (FixedSearchPrefix.encode x (p++[false]))=(fields p).map bit++tail := by
    simp [tape,spelling,fields,tail,List.append_assoc]
  rw [repr]
  exact all.mono (by omega)

end PhysicalPnp.FixedSearchNative
