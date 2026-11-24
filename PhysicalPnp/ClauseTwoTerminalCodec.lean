import PhysicalPnp.ClauseTwoTerminalContacts

/-! A standalone binary panel file carries the register width, two terminals,
and four endpoint addresses per switch. Unary addresses permit a direct
quadratic output-length bound on the original, possibly aliased SAT spelling. -/
namespace PhysicalPnp.ClauseTwoTerminal.Codec

open private frame unframe unframe_frame from PhysicalPnp.HistoryCNF

def number (i : ℕ) : Word := List.replicate i true ++ [false]

def getNumber : Word → Option (ℕ × Word)
  | [] => none
  | false::rest => some (0,rest)
  | true::rest => (getNumber rest).map (fun p=>(p.1+1,p.2))

theorem number_tail (i : ℕ) (rest : Word) : getNumber (number i++rest)=some (i,rest) := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [number,List.replicate_succ,getNumber] using ih

def readIndex (r : ℕ) (bits : Word) : Option (Fin r × Word) := do
  let (n,tail) ← getNumber bits
  if h : n<r then some (⟨n,h⟩,tail) else none

theorem index_tail (i : Fin r) (rest : Word) : readIndex r (number i.val++rest)=some (i,rest) := by
  simp [readIndex,number_tail,i.isLt]

def arc (a : Arc r) := number a.src.val ++ number a.dst.val
def readArc (r : ℕ) (bs : Word) : Option (Arc r × Word) := do
  let (i,more) ← readIndex r bs
  let (j,rest) ← readIndex r more
  return (⟨i,j⟩,rest)

theorem arc_tail (a : Arc r) (rest : Word) : readArc r (arc a++rest)=some (a,rest) := by
  simp [readArc,arc,List.append_assoc,index_tail]

def pair (a : Contact r) := arc a.left ++ arc a.right
def readPair (r : ℕ) (bs : Word) : Option (Contact r × Word) := do
  let (l,more) ← readArc r bs
  let (h,rest) ← readArc r more
  return (⟨l,h⟩,rest)

theorem pair_tail (a : Contact r) (rest : Word) : readPair r (pair a++rest)=some (a,rest) := by
  simp [readPair,pair,List.append_assoc,arc_tail]

def encode (P : Public) : Word :=
  number P.width ++ arc ⟨P.source,P.sink⟩ ++ frame pair P.switches

def parse (bs : Word) : Option Public := do
  let (r,more) ← getNumber bs
  let (ends,body) ← readArc r more
  let (cs,rest) ← unframe (readPair r) body
  if rest.isEmpty then some ⟨r,ends.src,ends.dst,cs⟩ else none

theorem roundtrip (P : Public) : parse (encode P)=some P := by
  have read := unframe_frame (pair (r:=P.width)) (readPair P.width) pair_tail P.switches []
  simp only [List.append_nil] at read
  simp [parse,encode,List.append_assoc,number_tail,arc_tail,read]

theorem size (P : Public) :
    (encode P).length ≤ 3*P.width+2+(4*P.width+1)*P.switches.length := by
  have arc_len (a : Arc P.width) : (arc a).length≤2*P.width := by
    simp only [arc,number,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    have := a.src.isLt
    have := a.dst.isLt
    omega
  have pair_len (a : Contact P.width) : (pair a).length≤4*P.width := by
    simp only [pair,List.length_append]
    have := arc_len a.left
    have := arc_len a.right
    omega
  have records (cs : List (Contact P.width)) :
      (frame pair cs).length≤1+(4*P.width+1)*cs.length := by
    induction cs with
    | nil => simp [frame]
    | cons a cs ih =>
      simp only [frame,List.length_cons,List.length_append,Nat.mul_add,Nat.mul_one]
      have := pair_len a
      omega
  have := records P.switches
  have := arc_len ⟨P.source,P.sink⟩
  simp only [encode,number,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

end PhysicalPnp.ClauseTwoTerminal.Codec
