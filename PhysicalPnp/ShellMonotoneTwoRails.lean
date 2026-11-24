import PhysicalPnp.ShellMonotonePolarity

/-! A matching two-rail, seven-tick control on the four signed eleven-bit
files. After seven self-plus-east XOR steps, the corner of the eight-site
edge contains the XOR of its eight initial bits. Four framing ones cancel.
The singleton lift implements this small table by increasing physical gates. -/

namespace PhysicalPnp.ShellMonotone.Polarity
open ShellSerial
open HistoryBoundaryCodeCapacity (Cells Separated)

def parityDevice : Device 2 Bool where
  load _ mark:=match mark with | .bit b=>b | _=>false
  tick _ a ports:=a ^^ (ports (0,true)).getD false
  read b:= !b

private def layers : ℕ→List Bool→List Bool
  | 0,row=>row
  | t+1,row=>let prior:=layers t row
             prior.zipWith (· ^^ ·) (prior.tail++[false])

private theorem under (row : List Bool) (h : row.length=8) (r : Site 2 6→Bool)
    (stored : ∀i : Fin 8,r (ShellEdgeSimulation.edge 0 6 i)=row[i.val]?.getD false) (t : ℕ) :
    ∀i : Fin 8,timeline parityDevice r t (ShellEdgeSimulation.edge 0 6 i)=(layers t row)[i.val]?.getD false := by
  have same_length (k : ℕ) : (layers k row).length=8 := by
    induction k with
    | zero=>exact h
    | succ k ih=>simp [layers,ih]
  induction t with
  | zero=>exact stored
  | succ t ih=>
    intro i
    have len:=same_length t
    have cur : i.val<(layers t row).length := by rw [len]; exact i.isLt
    change ((timeline parityDevice r t (ShellEdgeSimulation.edge 0 6 i)) ^^
      (((neighbor (ShellEdgeSimulation.edge 0 6 i) (0,true)).map (timeline parityDevice r t)).getD false))=_
    rw [ih,east_edge]
    simp only [layers,List.getElem?_zipWith,List.getElem?_eq_getElem cur]
    by_cases next : i.val+1<8
    · let j : Fin 8:=⟨i.val+1,next⟩
      have step : ShellEdgeSimulation.following i=some j := dif_pos next
      rw [step]
      simp only [Option.map_some,Option.getD_some,ih]
      have tailIndex : i.val<(layers t row).tail.length := by simp [len]; omega
      rw [List.getElem?_append_left tailIndex]
      simp [j,List.getElem?_tail,List.getElem?_eq_getElem (show i.val+1<(layers t row).length by omega)]
      simpa [j,List.getElem?_eq_getElem (show i.val+1<(layers t row).length by omega)] using ih j
    · have step : ShellEdgeSimulation.following i=none := dif_neg next
      have last : i.val=7 := by have := i.isLt; omega
      rw [step]
      simp [last,List.getElem?_append_right (show (layers t row).tail.length≤7 by simp [len]),len]

/-- The ordinary binary source rule on its promised words. -/
theorem four_control (a b : Bool) : answer parityDevice 6 7 (file a b) []=(a==b) := by
  let row:List Bool:=[true,true,a,false,false,true,true,b]
  have stored (i : Fin 8) :
      load parityDevice (file a b) [] (ShellEdgeSimulation.edge 0 6 i)=row[i.val]?.getD false := by
    rw [spelling]
    fin_cases i <;> rfl
  have atCorner:=under row rfl _ stored 7 0
  have eq : ShellEdgeSimulation.edge 0 6 0=origin 1 6 := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl
  rw [eq] at atCorner
  change (!(timeline parityDevice _ 7 (origin 1 6))) = (a==b)
  rw [atCorner]
  cases a <;> cases b <;> decide

def bitCode : Bool→Cells 2
  | false=>{0}
  | true=>{1}

private theorem separated : Separated bitCode := by
  intro a b
  cases a <;> cases b <;> decide

/-- Two binary rails suffice, with no private information supplied. -/
theorem two_suffice :
    ∃ D : Device 2 (Cells 2), Ordered D ∧ TwoRail D ∧ Verifies D 6 7 (fun w=>w=[]) := by
  refine ⟨lift bitCode parityDevice,ordered_lift ..,two_rail ..,?_⟩
  intro a b
  simp [answer_exact bitCode separated,four_control]

/-- Exact number of independently ordered Boolean storage rails for the
four-word task, even with arbitrary site-dependent input polarity and a
common witness set. The attaining device uses only the empty witness. -/
theorem least :
    (∃ D : Device 2 (Cells 2), Ordered D ∧ TwoRail D ∧ Verifies D 6 7 (fun w=>w=[])) ∧
    ∀ r (D : Device 2 (Cells r)), Ordered D → ∀ m t allowed,Verifies D m t allowed→2≤r :=
  ⟨two_suffice,fun _ D ord m t allowed correct=>at_least_two D ord m t allowed correct⟩

end PhysicalPnp.ShellMonotone.Polarity
