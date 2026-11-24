import PhysicalPnp.ShellSerial
import PhysicalPnp.ShellEdgeClasses

/-! The folded tape is a special case of the same port-labelled device that
updates every site of the cubical shell. One fixed table reads its wall tags
and its two ports in the first coordinate. No site identifier enters the table. -/

namespace PhysicalPnp.ShellSerial

def edgeTag (tags : Tags (d+2)) : Bool :=
  (List.finRange (d+1)).all (fun i => tags (i.succ,false))

private theorem tag_iff (p : Site (d+2) m) : edgeTag (walls p.val) = true ↔ ShellEdgeSimulation.OnEdge p := by
  simp [edgeTag, walls, ShellEdgeSimulation.OnEdge]

private theorem onInput_tag (p : Coord (d+2) m) : onInput p = edgeTag (walls p) := rfl

def edgeDevice (d : ℕ) (D : LocalDevice) : Device (d+2) (ShellEdgeSimulation.Pair D) where
  load tags mark :=
    if edgeTag tags then (D.load (tags (0,false)) mark, D.load false .blank) else ShellEdgeSimulation.blank D
  tick tags center ports :=
    if edgeTag tags then ShellEdgeSimulation.update D (ports (0,false)) center (ports (0,true)) else ShellEdgeSimulation.blank D
  read cell := D.read cell.1

private theorem axis_update (i j : Fin (m+2)) (d : ℕ) :
    Function.update (ShellEdgeSimulation.edge d m i).val 0 j = (ShellEdgeSimulation.edge d m j).val := by
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k => simp [Function.update_of_ne (Fin.succ_ne_zero k), ShellEdgeSimulation.edge]

theorem west_edge (d m : ℕ) (i : Fin (m+2)) :
    neighbor (ShellEdgeSimulation.edge d m i) (0,false) = (ShellEdgeSimulation.previous i).map (ShellEdgeSimulation.edge d m) := by
  simp only [neighbor, shift, ShellEdgeSimulation.coord_edge, Bool.false_eq_true, ↓reduceIte, ShellEdgeSimulation.previous]
  split
  · rename_i h
    rw [axis_update]
    exact site_on _
  · rfl

theorem east_edge (d m : ℕ) (i : Fin (m+2)) :
    neighbor (ShellEdgeSimulation.edge d m i) (0,true) = (ShellEdgeSimulation.following i).map (ShellEdgeSimulation.edge d m) := by
  simp only [neighbor, shift, ShellEdgeSimulation.coord_edge, ↓reduceIte, ShellEdgeSimulation.following]
  split
  · rename_i h
    rw [axis_update]
    exact site_on _
  · rfl

theorem edge_load (D : LocalDevice) (d m : ℕ) (x w : Word) :
    load (edgeDevice d D) (m := m) x w = ShellEdgeSimulation.load D d m (Verification.loadPair D x w) := by
  have test (i : Fin (m+2)) : (i == 0) = decide (i.val=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => h ▸ rfl, fun h => Fin.ext h⟩
  funext p
  by_cases onE : ShellEdgeSimulation.OnEdge p
  · rw [← ShellEdgeSimulation.edge_of onE]
    rw [ShellEdgeSimulation.load_edge]
    simp only [load, edgeDevice, onInput_tag, (tag_iff _).mpr (ShellEdgeSimulation.on_edge d m (p.val 0)), if_true,
      walls, Bool.false_eq_true, ↓reduceIte, ShellEdgeSimulation.coord_edge, test]
  · simp [load, edgeDevice, ShellEdgeSimulation.load, onE, show edgeTag (walls p.val) = false by
      simpa using mt (tag_iff p).mp onE]

theorem edge_step (D : LocalDevice) (d m : ℕ) (row : Site (d+2) m → ShellEdgeSimulation.Pair D) :
    next (edgeDevice d D) row = ShellEdgeSimulation.step D d m row := by
  funext p
  by_cases onE : ShellEdgeSimulation.OnEdge p
  · rw [← ShellEdgeSimulation.edge_of onE, ShellEdgeSimulation.step_edge]
    simp only [next, edgeDevice, (tag_iff _).mpr (ShellEdgeSimulation.on_edge d m (p.val 0)), if_true, west_edge, east_edge,
      Option.map_map, Function.comp_def]
  · simp [next, edgeDevice, ShellEdgeSimulation.step, onE, show edgeTag (walls p.val) = false by
      simpa using mt (tag_iff p).mp onE]

theorem edge_run (D : LocalDevice) (d m : ℕ) (x w : Word) (t : ℕ) :
    timeline (edgeDevice d D) (load (edgeDevice d D) (m := m) x w) t =
      ShellEdgeSimulation.run D d m (ShellEdgeSimulation.load D d m (Verification.loadPair D x w)) t := by
  induction t with
  | zero => exact edge_load D d m x w
  | succ t ih => rw [timeline, ShellEdgeSimulation.run, ih, edge_step]

theorem edge_answer (D : LocalDevice) (d m : ℕ) (x w : Word) (t : ℕ) :
    answer (edgeDevice d D) m t x w = ShellEdgeSimulation.report D d m x w t := by
  have corner : origin (d+1) m = ShellEdgeSimulation.reporter d m := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl
  change D.read (timeline (edgeDevice d D) (load (edgeDevice d D) x w) t (origin (d+1) m)).1 = _
  rw [edge_run, corner]
  rfl

/-- A homogeneous finite local table on the full shell. The side and time
are polynomials in the same public length; the alphabet is fixed across lengths. -/
def ShellP (d : ℕ) (L : Language) : Prop :=
  ∃ (k : ℕ) (D : Device (d+2) (Fin k)) (size ticks : Polynomial ℕ), ∀ x,
    answer D (size.eval x.length) (ticks.eval x.length) x [] = L x

/-- One framed certificate supplies all shell sites through the same input edge. -/
def ShellNP (d : ℕ) (L : Language) : Prop :=
  ∃ (k : ℕ) (D : Device (d+2) (Fin k)) (s size ticks : Polynomial ℕ), ∀ x,
    L x = true ↔ ∃ w : Word, w.length ≤ s.eval x.length ∧
      answer D (size.eval x.length) (ticks.eval x.length) x w = true

def changeAlphabet (e : A ≃ B) (D : Device d A) : Device d B where
  load tags mark := e (D.load tags mark)
  tick tags state ports := e (D.tick tags (e.symm state) (fun z => (ports z).map e.symm))
  read state := D.read (e.symm state)

private theorem relabel_run (e : A ≃ B) (D : Device d A) (row : Site d m → A) (t : ℕ) :
    timeline (changeAlphabet e D) (e ∘ row) t = e ∘ timeline D row t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [timeline, ih]
    funext p
    simp only [timeline, next, changeAlphabet, Function.comp_apply, Equiv.symm_apply_apply,
      Option.map_map]
    congr 2
    funext z
    cases neighbor p z <;> simp

theorem change_answer (e : A ≃ B) (D : Device (d+1) A) (m t : ℕ) (x w : Word) :
    answer (changeAlphabet e D) m t x w = answer D m t x w := by
  have start : load (changeAlphabet e D) (m := m) x w = e ∘ load D x w := rfl
  change D.read (e.symm (timeline (changeAlphabet e D) (load (changeAlphabet e D) x w)
    t (origin d m))) = _
  rw [start, relabel_run]
  simp [answer]

theorem p_to_shell (d : ℕ) (L : Language) (mem : InP L) : ShellP d L := by
  classical
  obtain ⟨M,p,works⟩ := ShellEdgeSimulation.p_forward d L mem
  letI := M.device.finiteState
  let e := Fintype.equivFin (ShellEdgeSimulation.Pair M.device)
  refine ⟨_, changeAlphabet e (edgeDevice d M.device), ShellEdgeSimulation.extent 0 p, ShellEdgeSimulation.ticks p, fun x => ?_⟩
  rw [change_answer, edge_answer]
  exact works x

theorem np_to_shell (d : ℕ) (L : Language) (mem : InNP L) : ShellNP d L := by
  classical
  obtain ⟨M,s,p,works⟩ := ShellEdgeSimulation.np_forward d L mem
  letI := M.device.finiteState
  let e := Fintype.equivFin (ShellEdgeSimulation.Pair M.device)
  refine ⟨_, changeAlphabet e (edgeDevice d M.device), s, ShellEdgeSimulation.extent s p, ShellEdgeSimulation.ticks p, fun x => ?_⟩
  simpa only [change_answer, edge_answer] using works x

end PhysicalPnp.ShellSerial
