import PhysicalPnp.HistoryWriterLogical

/-! Distinct witness and cell variables remain distinct after the binary SAT
parser interprets their little-endian numerals. A model of the finite
tableau consequently extends to all natural-numbered variables. -/
namespace PhysicalPnp.HistoryWriter.Logical

open Std.Sat HistoryCNF LocalCNF

def spell : Var k w d → Word :=
  Sum.elim (fun i => flags i.val) (Sum.elim (fun i => data i.val) Tuple.spell)

@[simp] theorem spell_present (i : Fin w) : spell (present (k:=k) (d:=d) i) = flags i.val := rfl
@[simp] theorem spell_data (i : Fin w) : spell (dataBit (k:=k) (d:=d) i) = data i.val := rfl
@[simp] theorem spell_cell (v : Grid k d) : spell (cell (w:=w) v) = Tuple.spell v := rfl

def address (v : Var k w d) := Tuple.number (spell v)

private theorem pack_pos (i t : ℕ) : 0 < Tuple.pack i t := by
  induction i with
  | zero => simp [Tuple.pack]
  | succ i ih => simp [Tuple.pack,ih]

private theorem pack_ne (i t : ℕ) : Tuple.pack i t ≠ 0 := (pack_pos i t).ne'
private theorem ne_pack (i t : ℕ) : 0 ≠ Tuple.pack i t := (pack_pos i t).ne

theorem address_injective (k w d : ℕ) : Function.Injective (@address k w d) := by
  rintro (i|j|u) (i'|j'|u') h
  all_goals
    simp only [address,spell,Sum.elim_inl,Sum.elim_inr,flags,data,Tuple.spell,Tuple.name,
      Tuple.field_number,show Tuple.number [] = 0 from rfl,Tuple.pack_eq,
      and_true,pack_ne,ne_pack,and_false,Nat.add_left_inj,not_false_eq_true] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact congrArg (fun a => Sum.inr (Sum.inl a)) (Fin.ext h)
  · exact congrArg (fun a => Sum.inr (Sum.inr a))
      (Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2)))

theorem meaning (F : BinarySATRaw.Formula) :
    BinarySATRaw.meaning F = CNF.relabel Tuple.number F := rfl

theorem file_iff (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ) :
    HistoryCNF.BinarySAT (file D e x w d z) ↔
      ∃ a : ℕ → Bool, CNF.eval (a ∘ Tuple.number) (raw D e x w d z) = true := by
  simp only [HistoryCNF.BinarySAT,parse,Option.some.injEq,exists_eq_left',meaning,CNF.eval_relabel]

end PhysicalPnp.HistoryWriter.Logical
