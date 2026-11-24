import PhysicalPnp.QuantumRawParity

/-! Compute each raw address from the sign-independent symbolic serializer.
Every independent sign occurs directly in its first two-literal edge clause.
An odd final edge uses a public framing zero as the second address. -/
namespace PhysicalPnp.QuantumRawParityPairs
open QuantumRawParity (Bits Source Address rawBit rows edges physical)
open private writeFrame literal from PhysicalPnp.QuantumRawParityChain
open private total_eq from PhysicalPnp.QuantumRawParityMachine

structure Ports (I : Type*) where
  left : I
  right : I
  distinct : left≠right

private theorem in_frame (emit : A→List (Source m)) (as : List A) (a : A) (ha : a∈as)
    (p : Source m) (hp : p∈emit a) : p∈writeFrame emit as := by
  induction as with
  | nil => contradiction
  | cons u us ih =>
    rw [writeFrame]
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp ha with rfl|inside
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (ih inside)

private theorem in_layout {c : List (Fin (m+1)×Source m)} (hc : c∈rows m) {l : Fin (m+1)×Source m} (hl : l∈c) :
    l.2∈QuantumRawParity.layout m := in_frame _ _ _ hc _ (in_frame _ _ _ hl _ List.mem_cons_self)

theorem direct_mem (i : Fin m) : Source.literal i false∈QuantumRawParity.layout m := by
  let c := [(i.castSucc,Source.fixed true),(i.succ,.literal i false)]
  have row : c∈rows m := List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp [edges,c]⟩))
  exact in_layout row (l:=(i.succ,.literal i false)) (by simp [c])

/-- Zero-based address three terminates the empty binary name of the
first endpoint's site zero. It is a framing bit, even when m=0. -/
theorem framing_zero (m : ℕ) : (QuantumRawParity.layout m)[3]?=some (.fixed false) := by
  change (writeFrame (writeFrame literal) ([(0,.fixed false)]::_))[3]?=_
  simp [writeFrame,literal]

private theorem true_mem (m : ℕ) : Source.fixed true∈QuantumRawParity.layout m := List.mem_cons_self

def offset (s : Source m) (mem : s∈QuantumRawParity.layout m) : Address m :=
  ⟨(QuantumRawParity.layout m).idxOf s,List.idxOf_lt_length_iff.mpr mem⟩

theorem offset_get (s : Source m) (mem : s∈QuantumRawParity.layout m) : (QuantumRawParity.layout m).get (offset s mem)=s :=
  List.idxOf_get (offset s mem).isLt

def data (i : Fin m) : Address m := offset (.literal i false) (direct_mem i)
def zero (m : ℕ) : Address m :=
  ⟨3,List.getElem?_eq_some_iff.mp (framing_zero m) |>.1⟩

theorem zero_tag (m : ℕ) : (QuantumRawParity.layout m).get (zero m)=Source.fixed false :=
  (List.getElem?_eq_some_iff.mp (framing_zero m)).2
def one (m : ℕ) : Address m := offset (.fixed true) (true_mem m)

private theorem tags {s u : Source m} (hs : s∈QuantumRawParity.layout m) (hu : u∈QuantumRawParity.layout m)
    (same : offset s hs=offset u hu) : s=u :=
  (offset_get s hs).symm.trans ((congrArg (QuantumRawParity.layout m).get same).trans (offset_get u hu))

theorem data_read (x : Bits m) (i : Fin m) : rawBit x (data i)=x i := by
  rw [QuantumRawParity.rawBit_eq,physical,data,offset_get]
  simp [Source.read]

theorem zero_read (x : Bits m) : rawBit x (zero m)=false := by
  rw [QuantumRawParity.rawBit_eq,physical,zero_tag]
  rfl

/-- Two distinct public addresses are available even for a zero-edge file. -/
def framing (m : ℕ) : Ports (Address m) :=
  ⟨one m,zero m,fun h=>by
    have seen := congrArg (QuantumRawParity.layout m).get h
    rw [one,offset_get,zero_tag] at seen
    exact Bool.noConfusion (Source.fixed.inj seen)⟩

private def oddPair (i : Fin m) : Ports (Address m) :=
  ⟨data i,zero m,fun h=>by
    have seen := congrArg (QuantumRawParity.layout m).get h
    rw [data,offset_get,zero_tag] at seen
    contradiction⟩

private def pair (i j : Fin m) : Ports (Address m) :=
  if h : i=j then oddPair i else
    ⟨data i,data j,fun eq=>h (Source.literal.inj (tags (direct_mem i) (direct_mem j) eq)).1⟩

def pairUp : List (Fin m)→List (Ports (Address m))
  | [] => []
  | [i] => [oddPair i]
  | i::j::rest => pair i j::pairUp rest

def schedule (m : ℕ) := pairUp (List.finRange m)

theorem pairs_count (is : List (Fin m)) : (pairUp is).length=(is.length+1)/2 := by
  induction is using pairUp.induct with
  | case1 => simp [pairUp]
  | case2 => simp [pairUp]
  | case3 i j rest ih =>
    simp only [pairUp,List.length_cons,ih]
    omega

theorem calls (m : ℕ) : (schedule m).length=(m+1)/2 := by simp [schedule,pairs_count]

def parity (file : I→Bool) (s : List (Ports I)) := s.foldr (fun e p=>(file e.left ^^ file e.right) ^^ p) false

private theorem pairs_value (x : Bits m) (is : List (Fin m)) (unique : is.Nodup) :
    parity (rawBit x) (pairUp is)=(is.map x).foldr Bool.xor false := by
  induction is using pairUp.induct with
  | case1 => rfl
  | case2 i => simp [parity,pairUp,oddPair,data_read,zero_read]
  | case3 i j rest ih =>
    have ne : i≠j := fun same=>(List.nodup_cons.mp unique).1 (same ▸ List.mem_cons_self)
    have tail := ih unique.tail.tail
    change ((rawBit x (pair i j).left ^^ rawBit x (pair i j).right) ^^ parity (rawBit x) (pairUp rest))=_
    simp [pair,ne,data_read,tail,Bool.xor_assoc]

theorem schedule_parity (x : Bits m) :
    parity (rawBit x) (schedule m)=HistoryCNF.binarySATLanguage (QuantumRawParity.word x) := by
  rw [schedule,pairs_value x _ (List.nodup_finRange m),←List.ofFn_eq_map,QuantumRawParity.decision]
  exact total_eq x

end PhysicalPnp.QuantumRawParityPairs
