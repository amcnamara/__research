import PhysicalPnp.ShellSerial
import PhysicalPnp.ShellEdgeSerial

/-! A natural-order input/witness stream enters only at the corner. After
the edge pipeline drains, a common installation tick calls each site's own
loader with its wall tags and its own resident mark. The arbitrary full-shell
transition then operates on all sites. Loading is charged even if the physical
edge truncates the frame. -/

namespace PhysicalPnp.ShellFullPort

open ShellSerial
open ShellEdgeSimulation.Serial (frame preload preload_ready)

def source (x w : Word) (t : ℕ) : Option Mark := (frame x w)[t]?

/-- Every mark is sent once in its original order. -/
theorem sent (x w : Word) :
    List.ofFn (fun i : Fin (frame x w).length=>source x w i.val)=(frame x w).map some := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have inside : i<(frame x w).length := by simpa using hj
    simp [source,List.getElem?_eq_getElem inside]

theorem quiet (x w : Word) (t : ℕ) (finished : (frame x w).length≤t) : source x w t=none :=
  List.getElem?_eq_none_iff.mpr finished

/-- No site other than the output corner can inspect the supplied mark. -/
theorem corner_only (d m : ℕ) (p : Site (d+2) m) (u v : Option Mark)
    (a b : Site (d+2) m→ShellEdgeSimulation.Serial.Cell)
    (port : p=ShellEdgeSimulation.reporter d m→u=v) (here : a p=b p)
    (near : ∀q,ShellEdgeSimulation.Adjacent p q→a q=b q) :
    ShellEdgeSimulation.Serial.step d m u a p=ShellEdgeSimulation.Serial.step d m v b p :=
  ShellEdgeSimulation.Serial.local_step d m p u v a b port here near

theorem edge_iff (p : Site (d+2) m) :
    onInput p.val=true ↔ ShellEdgeSimulation.OnEdge p := by
  simp [onInput,ShellEdgeSimulation.OnEdge]

theorem off_bus (d m : ℕ) (src : ℕ→Option Mark) (t : ℕ) (p : Site (d+2) m)
    (off : ¬ShellEdgeSimulation.OnEdge p) : ShellEdgeSimulation.Serial.run d m src t p=ShellEdgeSimulation.Serial.empty := by
  cases t <;> simp [ShellEdgeSimulation.Serial.run,ShellEdgeSimulation.Serial.step,off]

/-- The installation operation inspects exactly the storage and the geometric
tags at its own site. It does not read the public or private word. -/
def install (D : Device (d+2) A) (bus : Site (d+2) m→ShellEdgeSimulation.Serial.Cell) (p : Site (d+2) m) : A :=
  D.load (walls p.val) ((bus p).1.getD .blank)

theorem install_local (D : Device (d+2) A) (a b : Site (d+2) m→ShellEdgeSimulation.Serial.Cell) (p : Site (d+2) m)
    (same : (a p).1=(b p).1) : install D a p=install D b p := by simp only [install,same]

theorem installed (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading : ℕ)
    (ready : 2*(frame x w).length≤loading) :
    install D (ShellEdgeSimulation.Serial.run d m (source x w) loading)=load D x w := by
  funext p
  by_cases live : ShellEdgeSimulation.OnEdge p
  · have stored := ShellEdgeSimulation.Serial.finished d m (frame x w) loading ready (p.val 0)
    rw [ShellEdgeSimulation.edge_of live] at stored
    change ShellEdgeSimulation.Serial.run d m (source x w) loading p=((frame x w)[(p.val 0).val]?,none) at stored
    have nonnegative : ¬((p.val 0).val:ℤ)<0 := by omega
    simp [install,load,stored,(edge_iff _).mpr live,layout,frame,nonnegative]
  · have silent := off_bus d m (source x w) loading p live
    have away : onInput p.val=false := by simpa using mt (edge_iff p).mp live
    simp [install,load,away,silent,ShellEdgeSimulation.Serial.empty]

def row (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading t : ℕ) : Site (d+2) m→A :=
  timeline D (install D (ShellEdgeSimulation.Serial.run d m (source x w) loading)) t

def output (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading t : ℕ) : Bool :=
  D.read (row D m x w loading t (origin (d+1) m))

theorem row_eq (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading t : ℕ)
    (ready : 2*(frame x w).length≤loading) :
    row D m x w loading t=timeline D (load D x w) t := by rw [row,installed D m x w loading ready]

theorem output_eq (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading t : ℕ)
    (ready : 2*(frame x w).length≤loading) :
    output D m x w loading t=answer D m t x w := by rw [output,row_eq D m x w loading t ready]; rfl

noncomputable def clock (s ticks : Polynomial ℕ) : Polynomial ℕ := preload s+1+ticks

theorem clock_eq (s ticks : Polynomial ℕ) (n : ℕ) :
    (clock s ticks).eval n=2*(n+1+s.eval n)+1+ticks.eval n := by simp [clock,preload]

theorem bounded_output (D : Device (d+2) A) (m : ℕ) (s ticks : Polynomial ℕ) (x w : Word)
    (bound : w.length≤s.eval x.length) :
    output D m x w ((preload s).eval x.length) (ticks.eval x.length)=
      answer D m (ticks.eval x.length) x w :=
  output_eq _ _ _ _ _ _ (preload_ready _ _ _ bound)

end PhysicalPnp.ShellFullPort
