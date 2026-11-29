import FiveRowLoss

/-! Export signed integer rows and attaining words for an independent printer comparison. -/

open FiveRow

namespace FiveRowReplay

def sourceInstance (layout signs : Nat) (i : Fin 2) : Row (Fin 4) :=
  let sites : Fin 4 × Fin 4 × Fin 4 :=
    match layout, i.val with
    | 0, 0 => (2, 0, 3)
    | 0, _ => (1, 3, 2)
    | 1, _ => (3, 2, 1)
    | _, 0 => (0, 1, 2)
    | _, _ => (2, 1, 3)
  let literal (v : Fin 4) (j : Nat) : Literal (Fin 4) := ⟨v, signs.testBit (3*i.val+j)⟩
  ⟨literal sites.1 0, literal sites.2.1 1, literal sites.2.2 2⟩

def signedNumber (l : Literal Nat) : Int := if l.negative then -(l.site : Int) else l.site

def serializeRow (c : Row Nat) : String :=
  String.intercalate " " ([c.first, c.second, c.third].map (fun l => toString (signedNumber l)))

def pack (lastSite : Nat) (w : Nat → Bool) : Nat :=
  (List.range lastSite).foldl (fun acc k => acc + (if w (k+1) then 2^k else 0)) 0

def report (layout signs : Nat) (d : Printer) : IO Unit := do
  let F := sourceInstance layout signs
  let rows := String.intercalate " " ((numbered d F).map serializeRow)
  let words := (List.range 16).flatMap (fun x => [false, true].map (fun root =>
    toString (pack (5 + 2*width d) (optimalWord d F (fun i => x.testBit i.val) root))))
  let mode := if d = .bare then 0 else 1
  IO.println (toString layout ++ " " ++ toString signs ++ " " ++ toString mode ++ "|" ++
    rows ++ "|" ++ String.intercalate " " words)

end FiveRowReplay

def main : IO Unit := do
  for i in List.range 3 do
    for mask in List.range 64 do
      for d in [FiveRow.Printer.bare, .decorated] do
        FiveRowReplay.report i mask d
