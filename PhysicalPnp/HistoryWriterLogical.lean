import PhysicalPnp.HistoryWriterTuple

/-! The public history formula emitted by the native writer. Numerical
identifiers use one terminated unary field for witness-presence flags, two
for witness data, and three for space-time cell labels. -/
namespace PhysicalPnp.HistoryWriter.Logical

open Std.Sat LocalCNF

def flags (i : ℕ) := Tuple.field (i+1) []
def data (i : ℕ) := Tuple.field i (Tuple.field 0 [])
def node (row column state : ℕ) := Tuple.name row column state
def unit (address : Word) : BinarySATRaw.Formula := [[(address,true)]]

def boundary (w : ℕ) : BinarySATRaw.Formula := each fun j : Fin w =>
  if j.val=0 then [] else [[(flags j.val,false),(Tuple.field j.val [],true)]]

def left (D : LocalDevice) (e : D.State ≃ Fin k) (d : ℕ) : BinarySATRaw.Formula :=
  each fun j : Fin d => unit (node 0 j.val (e (D.load false .blank)))

def inputs (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (d : ℕ) : BinarySATRaw.Formula :=
  each fun i : Fin x.length =>
    unit (node 0 (d+i.val) (e (D.load (decide (i.val=0)) (.bit (x.get i)))))

def delimiter (D : LocalDevice) (e : D.State ≃ Fin k) (n d : ℕ) : BinarySATRaw.Formula :=
  unit (node 0 (d+n) (e (D.load (decide (n=0)) .delimiter)))

def certRow (D : LocalDevice) (e : D.State ≃ Fin k) (column i : ℕ) : BinarySATRaw.Formula :=
  [[(flags i,true),(node 0 column (e (D.load false .blank)),true)],
   [(flags i,false),(data i,true),(node 0 column (e (D.load false (.bit false))),true)],
   [(flags i,false),(data i,false),(node 0 column (e (D.load false (.bit true))),true)]]

def cert (D : LocalDevice) (e : D.State ≃ Fin k) (n w d : ℕ) : BinarySATRaw.Formula :=
  each fun i : Fin w => certRow D e (d+n+1+i.val) i.val

def right (D : LocalDevice) (e : D.State ≃ Fin k) (n w d z : ℕ) : BinarySATRaw.Formula :=
  each fun i : Fin z => unit (node 0 (d+n+w+1+i.val) (e (D.load false .blank)))

def outputs (D : LocalDevice) (e : D.State ≃ Fin k) (d : ℕ) : BinarySATRaw.Formula :=
  each fun q : Fin k => if D.read (e.symm q) then [] else [[(node d 0 q.val,false)]]

def raw (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ) : BinarySATRaw.Formula :=
  boundary w ++ left D e d ++ inputs D e x d ++ delimiter D e x.length d ++
    cert D e x.length w d ++ right D e x.length w d z ++ Tuple.formula e D.tick d ++ outputs D e d

def file (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ) :=
  BinarySATRaw.code (raw D e x w d z)

/-- All raw pieces are already clauses in the ordinary parser's language. -/
theorem parse (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ) :
    HistoryCNF.parse (file D e x w d z) = some (BinarySATRaw.meaning (raw D e x w d z)) :=
  BinarySATRaw.parse_code _

end PhysicalPnp.HistoryWriter.Logical
