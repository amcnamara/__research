import PhysicalPnp.DetectorPlacementQuenchReadout

/-! Recompute every transition weight as a rational from the public light pulses.
Enumerate short physical histories as a check on the symbolic first-hit law. -/
namespace QuenchChecks

open PhysicalPnp Std.Sat DetectorPlacement

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private inductive Gate (n : ℕ)
  | hot (i : Fin n)
  | cold (i : Fin n)
  | finish

private def partner (w : Fin n→Bool) (g : Gate n) (s : Pattern n) : Pattern n :=
  match g with
  | .hot i => Quench.hotMove i (w i) s
  | .cold i => DetectorPlacementMetropolis.toggle s (signal (i,w i))
  | .finish => if s=spare w then layout w else if s=layout w then spare w else s

private def weight (F : CNF (Fin n)) (d : ℕ) (g : Gate n) (s : Pattern n) : ℚ :=
  if s.card≤n+1 then
    match g with
    | .hot _ => 1
    | _ => (1/((d:ℚ)-1))^(DetectorPlacementMeasurement.missed (padded F) s)
  else 0

private def hop (F : CNF (Fin n)) (d : ℕ) (w : Fin n→Bool) (g : Gate n) (s : Pattern n) : ℚ :=
  let before := weight F d g s
  let after := weight F d g (partner w g s)
  match g with
  | .cold _ => after/(before+after)
  | _ => if before=0 then 0 else min 1 (after/before)

private def hit (F : CNF (Fin n)) (d : ℕ) (w : Fin n→Bool) : List (Gate n) → Pattern n → ℚ
  | [], s => if s.card≤n+1 && DetectorPlacementMeasurement.missed (padded F) s=0 then 1 else 0
  | g::rest,s =>
    if s.card≤n+1 && DetectorPlacementMeasurement.missed (padded F) s=0 then 1 else
      let p := hop F d w g s
      (1-p)*hit F d w rest s+p*hit F d w rest (partner w g s)

private def run (F : CNF (Fin n)) : IO (ℕ×ℕ) := do
  let sites : List (Site n) := [anchor,beacon] ++ (List.finRange n).flatMap (fun i=>[signal (i,false),signal (i,true)])
  let layouts := sites.sublists.map List.toFinset
  let gates := (List.finRange n).map Gate.hot ++ (List.finRange n).map Gate.cold ++ [.finish]
  let mut rows := 0
  let mut starts := 0
  for w in Transmission.assignments n do
    for d in ([2,4,8,256] : List ℕ) do
      for g in gates do
        for s in layouts do
          let s' := partner w g s
          let a := hop F d w g s
          let r := match g with | .finish => 2 | _ => 1
          check (0≤a && a≤1 && partner w g s'=s && Neighborhood.distance s s'≤r)
            "probability, involution or movement radius failed"
          check (weight F d g s*a == weight F d g s'*hop F d w g s') "pairwise flux failed"
          rows := rows+1
      let expected : ℚ := if F.eval w then (1-1/(d:ℚ))^n else 0
      for x in Transmission.assignments n do
        check (hit F d w gates (spare x) == expected) "physical first visit differs from exact law"
        starts := starts+1
  return (rows,starts)

def main : IO Unit := do
  let mut rows := 0
  let mut starts := 0
  for F in [([] : CNF (Fin 0)),[[]]] do
    let (r,s) ← run F
    rows := rows+r
    starts := starts+s
  for F in [([] : CNF (Fin 2)),[[]],[[(0,true)],[(1,false)]],
      [[(0,true),(1,true)],[(0,false),(1,false)]]] do
    let (r,s) ← run F
    rows := rows+r
    starts := starts+s
  let (r,s) ← run ([[(0,true),(1,false)],[(1,true),(2,true)],[(2,false),(0,true)]] : CNF (Fin 3))
  let success : ℚ := (255/256)^100
  check ((2:ℚ)/3 < success && (127/128:ℚ)^100 < 1/2) "100-site precision threshold failed"
  for k in [1,2,3,4] do
    let alive := ((List.range (2^k)).flatMap (fun a =>
      (List.range (2^k)).map (fun b => a≠0 && b≠0))).count true
    check (alive==(2^k-1)^2) "independent finite noise tape has incorrect occupancy count"
  IO.println s!"Checked {rows+r} thermal rows and {starts+s} full first-visit experiments, including empty, unsatisfiable and multiple-solution inputs."

end QuenchChecks

def main := QuenchChecks.main
