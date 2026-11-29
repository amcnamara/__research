import RobustEncoder
import RobustRouting

/-! Replay the signed printer and complete assignments with the gate and wire tables retained. -/
namespace RobustLift.Replay

def edges (s : Nat) : List Seam :=
  let arcs := (vertices s).flatMap fun v => (List.finRange 4).map fun j =>
    let u := neighbor s v ⟨j.val,by omega⟩
    (min u v,max u v)
  squash ((arcs.filter (fun e => e.1 != e.2)).mergeSort (fun a b =>
    decide (a.1<b.1 ∨ (a.1=b.1 ∧ a.2≤b.2))))

abbrev Paint := List (Seam × Fin 15)

def palette (s : Nat) : Paint := (edges s).foldl (fun p e =>
  let avoids := fun (j : Fin 15) => p.all (fun (h : Seam × Fin 15) =>
    h.2 != j || (h.1.1 != e.1 && h.1.2 != e.1 && h.1.1 != e.2 && h.1.2 != e.2))
  (e,((List.finRange 15).find? avoids).getD 0)::p) []

def greedyColor (p : Paint) (a b : Nat) := (p.lookup (a,b)).getD 0

structure Cache (n : Nat) where
  gateList : List (GateID n)
  wireList : List (Wire n)
  hubList : List (Hub n)
  gateSites : Array (Array Nat)
  hubSites : Array (Array Nat)
  compact : Array (Cell n)
  grouped : List Group
  wireStarts : List (Wire n × Nat)
  verifiedLinks : Nat

def prepare (F : Formula n) : Except String (Cache n) := do
  let gs := gates F
  let os := occurrences F
  let ks := wires F
  let hs := hubs F
  let mut owners : Array (Cell n) := #[]
  for o in os do
    for i in [:15] do owners := owners.push (.gate o i)
  let mut hb : Array (Array Nat) := #[]
  let mut wireStarts : List (Wire n × Nat) := []
  let mut checks := 0
  for k in ks do
    let s := side F k
    let p := palette s
    let colors := greedyColor p
    let es := joins s colors
    let glued := es.foldl glue []
    let start := owners.size
    wireStarts := (k,hb.size)::wireStarts
    for v in vertices s do
      let mut cells := #[]
      for i in [:39] do
        let originalName := 39*v+i
        let root := rep glued originalName
        if root != directSource es originalName then throw "a direct edge write has a different representative"
        checks := checks+1
        owners := owners.push (.hub k originalName)
        cells := cells.push (start+root)
      hb := hb.push cells
  let mut ga : Array (Array Nat) := #[]
  for (o,ord) in os.zipIdx do
    let p := placed F o
    let h := (wireStarts.lookup p.1).getD 0+p.2
    ga := ga.push ((List.range 15).map (fun i =>
      if i=attachIndex o.2 then hb[h]![(hubPin o.2).val]! else 15*ord+i)).toArray
  let ids := squash ((ga++hb).toList.flatMap Array.toList |>.mergeSort)
  let mut number := Array.replicate owners.size 0
  let mut compact : Array (Cell n) := #[]
  for old in ids do
    number := number.set! old compact.size
    compact := compact.push (owners.getD old (.hub .zero 0))
  ga := ga.map (fun mod => mod.map (fun old => number[old]!))
  hb := hb.map (fun mod => mod.map (fun old => number[old]!))
  let mut gsOut : Array Group := #[]
  for (g,i) in gs.zipIdx do
    let names := fun (m : Fin 6) (j : Nat) => ga[6*i+m.val]![j]!
    gsOut := gsOut ++ (gateGroups names (atGate F g).inverted).toArray
  for mod in hb do gsOut := gsOut ++ (cleanGroups 13 (fun j => mod[j]!)).toArray
  return ⟨gs,ks,hs,ga,hb,compact,gsOut.toList,wireStarts,checks⟩

def literalOfInt (k : Int) : Literal := ⟨k.natAbs,decide (k<0)⟩

def fixtures : List (List Clause) :=
  let make := fun (t : Triple Int) => triple literalOfInt t
  [[make (-1,-2,-3)], [make (3,1,2)], [make (-7,2,5),make (5,-7,-2)],
   (List.range 8).map fun i =>
     let lit := fun (j : Nat) => if i.testBit j then -((j+1 : Nat) : Int) else ((j+1 : Nat) : Int)
     make (lit 0,lit 1,lit 2)]

def numbers (r : Signed) : List Int :=
  let val := fun (i : Nat) (b : Bool) => if b then -(i : Int) else (i : Int)
  [val r.names.1 r.neg.1,val r.names.2.1 r.neg.2.1,val r.names.2.2 r.neg.2.2]

def pack (cells : Array Twin) : String := String.mk (cells.toList.map (fun t =>
  Char.ofNat (48+t.1.toNat+2*t.2.toNat)))

def readCells (cells : Array Twin) (site : Nat) :=
  atBit (cells.getD ((site-1)/2) (false,false)) ((site-1)%2==1)

def probe (F : Formula n) (s : Cache n) (sites : List Nat) (rs : List Signed) (id : Nat) (cells : Array Twin) : IO Unit := do
  let word := readCells cells
  let offsets := s.wireList.map (fun k =>
    let start := (s.wireStarts.lookup k).getD 0
    let tag := fun v => opinion (fun i => cells.getD (s.hubSites[start+v]![i]!) (false,false))
    (k,majority (vertices (side F k)) tag))
  let root := (offsets.lookup .zero).getD false
  let x := fun u => (offsets.lookup (.input u)).getD false ^^ root
  let bits := String.mk (sites.map fun k => if x k then '1' else '0')
  let errors := rs.foldl (fun acc row => acc+(wrong word row).toNat) 0
  IO.println s!"D {id} {bits} {oldLoss F x} {errors} {pack cells}"

def enumerateRows (groups : List Group) (start : Nat) :=
  (groups.zipIdx start).flatMap fun (g,i) => even.map (signed g i)

theorem enumerateRows_eq (groups : List Group) (start : Nat) :
    enumerateRows groups start=numberedRows start groups := by
  induction groups generalizing start with
  | nil => rfl
  | cons g gs ih => simp [enumerateRows,numberedRows,List.zipIdx_cons] at *; rw [ih]

def checkDirect (F : Formula n) (s : Cache n) : Except String Nat := do
  let palettes := s.wireList.map (fun k => (k,palette (side F k)))
  let c : Colors n := fun k => greedyColor ((palettes.lookup k).getD [])
  let ids := roster F c
  if ids != s.compact.toList then throw "the retained compact names differ from the mathematical roster"
  let mut checked := 0
  for (o,j) in (occurrences F).zipIdx do
    for i in [:15] do
      if ids.idxOf (rawGate F c o i) != s.gateSites[j]![i]! then throw "direct gate address mismatch"
      checked := checked+1
  for (h,j) in (hubs F).zipIdx do
    for i in [:39] do
      if ids.idxOf (rawHub F c h i) != s.hubSites[j]![i]! then throw "direct hub address mismatch"
      checked := checked+1
  return checked

def report (index : Nat) (clauses : List Clause) : IO Unit := do
  let F : Formula clauses.length := fun i => clauses[i.val]!
  let s ← IO.ofExcept (prepare F)
  let rs := enumerateRows s.grouped 0
  let sites := squash ((clauses.flatMap (fun t => [t.1.site,t.2.1.site,t.2.2.site])).mergeSort)
  IO.println s!"I {index} {s.gateList.length} {s.hubList.length} {s.compact.size} {s.verifiedLinks} {rs.length}"
  if index=0 then
    let tested ← IO.ofExcept (checkDirect F s)
    IO.println s!"A {tested}"
  for r in rs do IO.println ("R " ++ String.intercalate " " ((numbers r).map toString))
  for a in [:2^sites.length] do
    let x := fun (k : Nat) => a.testBit (sites.idxOf k)
    for r in [false,true] do
      let cells := s.compact.map (cellSection F (propagate F x) r)
      IO.println s!"W {a} {r.toNat} {pack cells}"
  let seed := s.compact.map (cellSection F (propagate F (fun _ => false)) false)
  for id in [:6] do
    let cells := ((List.range s.compact.size).map (fun i =>
      let t := seed[i]!
      match id with
      | 0 => (false,false)
      | 1 => (true,true)
      | 2 => if i=17 then (!t.1,t.2) else t
      | 3 => if i%17=1 then (t.1,!t.2) else t
      | 4 => ((i*29+7)%127<61,(i*17+5)%131<69)
      | _ => match s.compact.getD i (.hub .zero 0) with
        | .hub .zero p => if (p/39)%2=0 then (t.1,!t.2) else t
        | _ => t)).toArray
    probe F s sites rs id cells
  IO.println "E"

end RobustLift.Replay

def main (args : List String) : IO Unit := do
  for (cs,i) in RobustLift.Replay.fixtures.zipIdx do
    if args.isEmpty || args.contains (toString i) then RobustLift.Replay.report i cs
