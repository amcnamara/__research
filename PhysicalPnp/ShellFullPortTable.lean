import PhysicalPnp.ShellFullPortCorner
import PhysicalPnp.ShellFullEdge

/-! The single-port run uses one finite driven transition table across all
side lengths and all physical sites. Its only inputs are the fixed wall tags,
the center state, the usual labeled neighbor ports and the live corner line.
Every other installation site receives the same silent line throughout. -/

namespace PhysicalPnp.ShellFullPort.Corner

open ShellSerial
open private tag_iff from PhysicalPnp.ShellFullEdge

structure Command where
  mark : Option Mark
  start : Bool
  deriving DecidableEq, Fintype

def silent : Command := ⟨none,false⟩

def drive (p : Site (d+2) m) (c : Command) : Command :=
  if p=origin (d+1) m then c else silent

theorem quiet_away (p : Site (d+2) m) (off : p≠origin (d+1) m) (c : Command) :
    drive p c=silent := if_neg off

/-- This function's argument types contain neither size, coordinates, nor
time. For a fixed dimension and original finite alphabet it is a finite table. -/
def table (D : Device (d+2) A) (tags : Tags (d+2)) (input : Command) (self : State A)
    (ports : Port (d+2)→Option (State A)) : State A :=
  (if edgeTag tags then
     let arrival:=if tags (0,false) then input.mark else (ports (0,false)).bind (fun c=>c.1.2)
     ShellEdgeSimulation.Serial.relay arrival self.1
   else ShellEdgeSimulation.Serial.empty,
   Wave.transition D tags input.start (self.1.1.getD .blank) self.2 (fun z=>(ports z).map Prod.snd))

private theorem edge_at_origin (d m : ℕ) (j : Fin (m+2)) :
    ShellEdgeSimulation.edge d m j=origin (d+1) m ↔ j=0 := by
  rw [same_corner]
  constructor
  · intro h
    exact congrArg (fun s : Site (d+2) m=>s.val 0) h
  · rintro rfl
    rfl

private theorem relay_table (D : Device (d+2) A) (p : Site (d+2) m) (c : Command)
    (row : Site (d+2) m→State A) :
    (table D (walls p.val) (drive p c) (row p) (fun z=>(neighbor p z).map row)).1=
      ShellEdgeSimulation.Serial.step d m c.mark (fun q=>(row q).1) p := by
  by_cases live : ShellEdgeSimulation.OnEdge p
  · obtain ⟨i,rfl⟩ : ∃ i,p=ShellEdgeSimulation.edge d m i := ⟨_,(ShellEdgeSimulation.edge_of live).symm⟩
    simp only [table,(tag_iff _).mpr live,if_true,
      ShellEdgeSimulation.Serial.step,live,ShellEdgeSimulation.coord_edge,
      walls,Bool.false_eq_true,if_false,west_edge]
    by_cases zero : i=0
    · subst i
      simp [drive,(edge_at_origin d m 0).mpr rfl,ShellEdgeSimulation.previous]
    · have pos : 0<i.val := Fin.pos_iff_ne_zero.mpr zero
      simp [zero,ShellEdgeSimulation.previous,pos,Option.map_map]
  · have off : edgeTag (walls p.val)=false := by simpa using mt (tag_iff p).mp live
    simp [table,ShellEdgeSimulation.Serial.step,off,live]

theorem table_step (D : Device (d+2) A) (p : Site (d+2) m) (c : Command)
    (row : Site (d+2) m→State A) :
    table D (walls p.val) (drive p c) (row p) (fun z=>(neighbor p z).map row)=
      step D c.mark c.start row p := by
  apply Prod.ext
  · exact relay_table D p c row
  · have h : (drive p c).start = (if p=origin (d+1) m then c.start else false) := by
      by_cases home : p=origin (d+1) m <;> simp [drive,home,silent]
    simp only [table,step,h,Option.map_map]
    rfl

/-- Operational execution using only the table, the local port wiring and
the one driven corner. -/
def physical (D : Device (d+2) A) (m : ℕ) (commands : ℕ→Command) : ℕ→Site (d+2) m→State A
  | 0=>fun _=>blank
  | t+1=>let row:=physical D m commands t
         fun p=>table D (walls p.val) (drive p (commands t)) (row p) (fun z=>(neighbor p z).map row)

theorem physical_eq (D : Device (d+2) A) (m : ℕ) (commands : ℕ→Command) (t : ℕ) :
    physical D m commands t=run D m (fun t=>(commands t).mark) (fun t=>(commands t).start) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    rw [physical,ih]
    exact table_step D p (commands t) _

def commands (x w : Word) (loading t : ℕ) : Command := ⟨source x w t,pulse loading t⟩

theorem readout (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading t : ℕ)
    (ready : 2*(ShellEdgeSimulation.Serial.frame x w).length≤loading) :
    (Wave.visible ((physical D m (commands x w loading) (loading+1+3*t) (origin (d+1) m)).2)).any D.read=
      answer D m t x w := by
  rw [physical_eq]
  exact output_eq D m x w loading t ready

end PhysicalPnp.ShellFullPort.Corner
