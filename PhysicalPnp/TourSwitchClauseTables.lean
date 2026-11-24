import PhysicalPnp.TourSwitchClauseProgram
import PhysicalPnp.TourSwitchBranchTables

/-! Materialize both alternatives before any control setting is given.
The checker composes dense successor arrays and follows their actual orbit. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Equiv Equiv.Perm Std.Sat
open TourSwitchMerge (Table Stores initial initial_stores check)
open TourSwitchBranch (compose compose_stores)

abbrev states (s b : ℕ) := (s+1)*(b+1)
def number (s b : ℕ) : Site s b ≃ Fin (states s b) := finProdFinEquiv
def stored (e : V ≃ Fin d) (p : Perm V) := initial (e.permCongr p)

structure Bank (n d : ℕ) where
  start : Table d
  gates : Vector (Table d × Table d) n

def build (s : ℕ) (F : CNF (Fin n)) : Bank n (states s F.length) :=
  let e:=number s F.length
  let gate i f:=stored e (rotate (pulse s F i f))
  ⟨stored e (rotate (port F.length s)*bridge s F.length),
    Vector.ofFn fun i=>(gate i false,gate i true)⟩

def composeRows : List (Table d) → Table d
  | [] => initial 1
  | t::ts => compose (composeRows ts) t

private theorem named_mul (e : V ≃ Fin d) (p q : Perm V) :
    e.permCongr p * e.permCongr q=e.permCongr (p*q) := by
  ext x
  simp [Equiv.permCongr_apply,mul_apply]

private theorem composed (e : V ≃ Fin d) (gs : List (Perm V)) :
    Stores (composeRows (gs.map (stored e))) (e.permCongr (TourSwitchLayers.runList gs)) := by
  induction gs with
  | nil =>
    have id : e.permCongr 1=1 := by ext x; simp [Equiv.permCongr_apply]
    simpa [composeRows,TourSwitchLayers.runList,id] using (initial_stores (1 : Perm (Fin d)))
  | cons g gs ih =>
    have trace:=compose_stores ih (initial_stores (e.permCongr g))
    rwa [named_mul] at trace

def chosen (B : Bank n d) (a : Fin n→Bool) : List (Table d) :=
  List.ofFn fun i=>let pair:=B.gates.get i; if a i then pair.2 else pair.1

def successor (B : Bank n d) (a : Fin n→Bool) : Table d := compose (composeRows (chosen B a)) B.start
def inspect (B : Bank n d) (a : Fin n→Bool) := (check (successor B a)).value

theorem successor_stores (s : ℕ) (F : CNF (Fin n)) (a : Fin n→Bool) :
    Stores (successor (build s F) a) ((number s F.length).permCongr (program s F a)) := by
  let e:=number s F.length
  let gs:=List.ofFn fun i=>rotate (pulse s F i (a i))
  have selected : chosen (build s F) a=gs.map (stored e) := by
    rw [chosen,List.map_ofFn]
    congr 1
    funext i
    cases h:a i <;> simp [build,e,gs,Vector.get,h]
  have main:=compose_stores (composed e gs) (initial_stores (e.permCongr (rotate (port F.length s)*bridge s F.length)))
  rw [named_mul] at main
  rw [successor,selected]
  exact main

theorem inspect_iff (F : CNF (Fin n)) (a : Fin n→Bool) :
    inspect (build (slots F) F) a=true ↔ F.eval a=true := by
  rw [inspect,TourSwitchMerge.check_spec _ _ (successor_stores _ F a),
    TourSwitchPresentation.conjugate_tour,full_cycle_iff]

/-- Dense cells in the start table and the public pair for every name. -/
def cells (n d : ℕ) := (2*n+1)*d

theorem stored_cells (B : Bank n d) :
    B.start.toArray.size + (B.gates.toList.map (fun p=>p.1.toArray.size+p.2.toArray.size)).sum = cells n d := by
  simp [cells,List.map_const',List.sum_replicate_nat]; ring

end PhysicalPnp.TourSwitchClauseRouter
