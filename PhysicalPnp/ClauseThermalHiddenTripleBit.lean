import PhysicalPnp.ClauseThermalHiddenTripleRaw

/-! On the public fixed-width files, the fifth clause's third literal
contains the verdict in its sign. The bit address is zero-based and
depends only on the public host width. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple
open Std.Sat (CNF)
open ClauseThermalPinTomography (parityFile)
open private frame emitLiteral emitFormula framed_bits_length from PhysicalPnp.HistoryCNF

def nameWidth (n : ℕ) := (ClauseRegularPad.sites n).size+1
def verdictAddress (n : ℕ) := 52+28*nameWidth n

private theorem frame_length (emit : α→Word) (xs : List α) (width : ℕ)
    (shape : ∀a∈xs,(emit a).length+1=width) : (frame emit xs).length=xs.length*width+1 := by
  induction xs with
  | nil => simp [frame]
  | cons a xs ih =>
    have one := shape a (.head _)
    have rest := ih (fun u member=>shape u (.tail _ member))
    simp only [frame,List.length_cons,List.length_append,Nat.add_mul,one_mul]
    omega

private theorem frame_at (emit : α→Word) (xs : List α) (width : ℕ)
    (shape : ∀a∈xs,(emit a).length+1=width) {i u : ℕ} {a : α} {b : Bool}
    (atRow : xs[i]?=some a) (atBit : (emit a)[u]?=some b) :
    (frame emit xs)[i*width+1+u]?=some b := by
  induction xs generalizing i with
  | nil => simp at atRow
  | cons h xs ih =>
    cases i with
    | zero =>
      have eq : h=a := Option.some.inj atRow
      subst h
      obtain ⟨small,_⟩ := List.getElem?_eq_some_iff.mp atBit
      simpa only [frame,Nat.zero_mul,Nat.zero_add,Nat.add_comm 1 u,List.getElem?_cons_succ,
        List.getElem?_append_left small] using atBit
    | succ i =>
      have next := ih (fun item member=>shape item (.tail _ member)) (i:=i) atRow
      have size := shape h (.head _)
      have idx : (i+1)*width+1+u=((emit h).length+(i*width+1+u))+1 := by
        rw [Nat.add_mul,one_mul]
        omega
      rw [frame,idx,List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact next

private def numeric (T : Triple n) (b : Bool) : CNF ℕ :=
  (form T b).relabel (fun j=>(address _ j).val)

private theorem uniform_numeric (T : Triple n) (b : Bool) :
    uniformFile T b=emitFormula (numeric T b) := by
  simp [uniformFile,HistoryCNF.serialize,numeric,CNF.relabel_relabel,Function.comp_def]

private theorem table_shape (T : Triple n) (b : Bool) (c : CNF.Clause ℕ) (mem : c∈numeric T b) :
    c.length=3 ∧ ∀l∈c,l.1.bits.length=nameWidth n := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  refine ⟨(List.length_map ..).trans ((shape T b r hr).2),?_⟩
  intro l member
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
  exact (SerializedCNFSize.digits_spec _).trans (address_bits v.1)

private theorem fifth (T : Triple n) (b : Bool) :
    ∃ c l,(numeric T b)[4]?=some c ∧ c[2]?=some l ∧ l.2=b := by
  rw [numeric,exposed,CNF.relabel_append]
  cases b <;> exact ⟨_,_,rfl,rfl,rfl⟩

/-- Two row/literal frame headers precede the polarity within a row.
Each preceding literal contributes 3+2w, each preceding row contributes
2+3(3+2w), where w is the name width. -/
theorem verdict_bit (T : Triple n) (b : Bool) :
    (uniformFile T b)[verdictAddress n]?=some b := by
  let L := 3+2*nameWidth n
  let W := 2+3*L
  have literal (c : CNF.Clause ℕ) (member : c∈numeric T b) (l : ℕ×Bool) (hl : l∈c) :
      (emitLiteral l).length+1=L := by
    simp only [emitLiteral,List.length_cons,framed_bits_length,(table_shape T b c member).2 l hl]
    dsimp [L]
    omega
  have clauseSize (c : CNF.Clause ℕ) (mem : c∈numeric T b) : (frame emitLiteral c).length+1=W := by
    rw [frame_length _ c L (literal c mem),(table_shape T b c mem).1]
    dsimp [W]
    omega
  obtain ⟨c,l,atRow,atLiteral,polarity⟩ := fifth T b
  have bit : (emitLiteral l)[0]?=some b := congrArg some polarity
  have inside := frame_at emitLiteral c L (literal c (List.mem_of_getElem? atRow)) atLiteral bit
  have outside := frame_at (frame emitLiteral) (numeric T b) W clauseSize atRow inside
  have off : 4*W+1+(2*L+1+0)=verdictAddress n := by dsimp [W,L,verdictAddress]; ring
  rw [uniform_numeric,←off]
  exact outside

theorem address_in_bounds (T : Triple n) (b : Bool) : verdictAddress n<(uniformFile T b).length :=
  (List.getElem?_eq_some_iff.mp (verdict_bit T b)).choose

/-- Once given the width and an indexed input, the only file access is at
the displayed address. A missing bit has default value false. -/
def verdictLookup (n : ℕ) (src : Word) : Bool := (src[verdictAddress n]?).getD false

theorem indexed_verdict (T : Triple n) (b : Bool) :
    verdictLookup n (uniformFile T b)=HistoryCNF.binarySATLanguage (uniformFile T b) := by
  rw [verdictLookup,verdict_bit]
  apply Bool.eq_iff_iff.mpr
  exact (HistoryCNF.binarySATLanguage_correct _).trans (uniform_sat T b) |>.symm

theorem port_bound (n : ℕ) : verdictAddress n<bitLength n := by
  let w := nameWidth n
  let W := 2+3*(3+2*w)
  have minimum := Nat.mul_le_mul_right W (show 8≤8+12*n by omega)
  change 52+28*w<1+(8+12*n)*W
  dsimp [W] at minimum ⊢
  omega

def signPort (n : ℕ) : Fin (bitLength n) := ⟨verdictAddress n,port_bound n⟩

def indexedFile (T : Triple n) (b : Bool) (i : Fin (bitLength n)) : Bool :=
  (uniformFile T b)[i.val]'(by rw [uniform_length]; exact i.isLt)

/-- With n public, an addressed memory oracle receives one query and its
reply is the output bit. No copy of the raw file is required in this interface. -/
def probeSign (n : ℕ) (readBit : Fin (bitLength n)→Bool) : Bool := readBit (signPort n)

theorem one_probe (T : Triple n) (b : Bool) : probeSign n (indexedFile T b)=b := by
  have eq := verdict_bit T b
  rw [List.getElem?_eq_getElem (address_in_bounds T b)] at eq
  exact Option.some.inj eq

/-- The two files have the same length, so a verdict using length alone
fails on one member of every nonempty pair. -/
theorem width_only_fails (T : Triple n) (guess : ℕ→Bool) :
    ∃b,guess (uniformFile T b).length≠HistoryCNF.binarySATLanguage (uniformFile T b) := by
  refine ⟨!(guess (bitLength n)),?_⟩
  rw [uniform_length,←indexed_verdict,verdictLookup,verdict_bit]
  cases guess (bitLength n) <;> decide

theorem hundred_address : nameWidth 100=11 ∧ verdictAddress 100=360 ∧ bitLength 100=93017 := by
  have size : (ClauseRegularPad.sites 100).size=10 :=
    Nat.le_antisymm (Nat.size_le.mpr (by norm_num [ClauseRegularPad.sites]))
      (Nat.succ_le_of_lt (Nat.lt_size.mpr (show 2^9≤ClauseRegularPad.sites 100 by norm_num [ClauseRegularPad.sites])))
  norm_num [verdictAddress,nameWidth,bitLength,size]

end PhysicalPnp.ClauseThermalHiddenTriple
