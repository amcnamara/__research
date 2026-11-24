import PhysicalPnp.HistoryWriterTuple
import PhysicalPnp.HistoryWriterRecordCode

/-! The numeral for a cell is precisely its canonical word of three unary
fields. Its numerical magnitude can be large; its exact tape width grows
linearly in the three indices. -/
namespace PhysicalPnp.HistoryWriter.Tuple

private theorem pack_pos (i v : ℕ) : 0<pack i v := by
  induction i with
  | zero=>simp [pack]
  | succ i ih=>simp [pack,ih]

theorem pack_bits (i v : ℕ) : (pack i v).bits=field i v.bits := by
  induction i with
  | zero=>simp [pack,field]
  | succ i ih=>
    rw [pack,Nat.bit0_bits _ (pack_pos ..).ne',ih]
    simp [field,List.replicate_succ]

theorem canonical (r j q : ℕ) : (numeric r j q).bits=name r j q := by
  simp only [numeric,name,field_number,pack_bits,show number []=0 from rfl,Nat.zero_bits]

theorem name_bits (r j q : ℕ) : (name r j q).length=r+j+q+3 := by
  simp [name,field]; omega

/-- A literal's sign, digit markers, and terminating digit marker are all
included. The clause header and its terminator are accounted separately. -/
theorem literal_bits (r j q : ℕ) (v : Bool) :
    (BinarySATRaw.literalCode (name r j q,v)).length=2*(r+j+q+3)+2 := by
  have size (s : Word) : (BinarySATRaw.digitsCode s).length=2*s.length+1 := by
    induction s with
    | nil=>rfl
    | cons b s ih=>
      change (true::b::BinarySATRaw.digitsCode s).length=_
      simp [ih]; omega
  simp [BinarySATRaw.literalCode,size,name_bits]

end PhysicalPnp.HistoryWriter.Tuple
