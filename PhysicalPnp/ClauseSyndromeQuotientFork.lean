import PhysicalPnp.ClauseSyndromeQuotientBinary
import PhysicalPnp.ClauseSyndromeQuotientWork

/-! The two free centers occupy opposite rails. Each remaining sensor toggles
its private site and a choice of one of the two centers. Requesting the centers
alone defeats both fixed-rail Gaussian writers. Eliminating the centers leaves
only equal pairs and reconstructs the original physical settings. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient.Fork

open scoped symmDiff

def lo (n : ℕ) : Fin (n+2) := 0
def hi (n : ℕ) : Fin (n+2) := (0 : Fin (n+1)).succ
def tip (i : Fin n) : Fin (n+2) := i.succ.succ

@[simp] theorem hi_ne_lo (n : ℕ) : hi n≠lo n := Fin.succ_ne_zero _
@[simp] theorem lo_ne_hi (n : ℕ) : lo n≠hi n := (hi_ne_lo n).symm
@[simp] theorem tip_ne_lo (i : Fin n) : tip i≠lo n := Fin.succ_ne_zero _
@[simp] theorem lo_ne_tip (i : Fin n) : lo n≠tip i := (tip_ne_lo i).symm
@[simp] theorem tip_ne_hi (i : Fin n) : tip i≠hi n := fun eq=>Fin.succ_ne_zero _ (Fin.succ_inj.mp eq)
@[simp] theorem hi_ne_tip (i : Fin n) : hi n≠tip i := (tip_ne_hi i).symm

def low (n : ℕ) : Cell (n+2) := ⟨{lo n},∅⟩
def high (n : ℕ) : Cell (n+2) := ⟨∅,{hi n}⟩
def fork (i : Fin n) : Cell (n+2) := ⟨insert (lo n) {tip i},insert (hi n) {tip i}⟩
def cells (n : ℕ) := low n :: high n :: (List.finRange n).map fork
def target (n : ℕ) : Signal (n+2) := {lo n,hi n}

@[simp] theorem cell_count (n : ℕ) : (cells n).length=n+2 := by simp [cells]

private theorem strip_high (n : ℕ) : Tile.liftCell (project {lo n}) (high n)=high n := by
  simp [high,Tile.liftCell,Finset.erase_eq_of_not_mem]

private theorem strip_fork (i : Fin n) :
    Tile.liftCell (project {hi n}) (Tile.liftCell (project {lo n}) (fork i))=
      ⟨{tip i},{tip i}⟩ := by
  simp [fork,Tile.liftCell,Finset.erase_eq_of_not_mem]

theorem empty (n : ℕ) (t : Signal (n+2)) : (prepare (cells n) t).leaf.1=[] := by
  unfold prepare
  rw [cell_count,cells]
  rw [build_front (n+1) _ .left _ t (by simp [binary,low])]
  change (build (n+1) ((high n::(List.finRange n).map fork).map (Tile.liftCell (project {lo n})))
    (project {lo n} t)).leaf.1=[]
  rw [List.map_cons,strip_high]
  rw [build_front n _ .right _ _ (by simp [binary,high])]
  apply empty_of_binary
  · simp
  · intro c h
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
    change (binary (Tile.liftCell (project {hi n}) (Tile.liftCell (project {lo n}) (fork i)))).isSome=true
    rw [strip_fork,binary_iff]
    exact Or.inr (Or.inl rfl)

private theorem missing (p : Fin r) (xs : List (Signal r)) (h : ∀s∈xs,p∉s) (s : Signal r) (ps : p∈s) :
    s∉span xs := by
  induction xs generalizing s with
  | nil=>intro ok
         have eq : s=∅ := by simpa [span] using ok
         simp [eq] at ps
  | cons a xs ih=>
    have miss:=h a List.mem_cons_self
    have old:=fun v hv=>h v (List.mem_cons_of_mem a hv)
    intro ok
    rcases (mem_span_cons ..).mp ok with m|m
    · exact ih old _ ps m
    · exact ih old _ (Finset.mem_symmDiff.mpr (Or.inr ⟨ps,miss⟩)) m

theorem neither_rail (n : ℕ) :
    target n∉span ((cells n).map Cell.left) ∧ target n∉span ((cells n).map Cell.right) := by
  constructor
  · apply missing (hi n) _ _ _ (by simp [target])
    simp [cells,low,high,fork,List.map_map,Function.comp_def]
  · apply missing (lo n) _ _ _ (by simp [target])
    simp [cells,low,high,fork,List.map_map,Function.comp_def]

private theorem off_read (cs : List (Cell r)) : reading cs (List.replicate cs.length .off)=some ∅ := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp [List.replicate_succ,reading,Cell.read,ih]

theorem reachable_target (n : ℕ) : target n∈outputs (cells n) := by
  let leaves:=(List.finRange n).map fork
  apply (reachable ..).mpr ⟨.left::.right::List.replicate leaves.length .off,?_⟩
  change ((reading leaves (List.replicate leaves.length .off)).map
    (fun s=>({hi n}:Signal (n+2)) ∆ s)).map (fun s=>({lo n}:Signal (n+2)) ∆ s)=_
  rw [off_read]
  apply congrArg some
  ext i
  by_cases x : i=lo n <;> by_cases y : i=hi n <;> simp_all [target,Finset.mem_symmDiff]

theorem solved (n : ℕ) : (solve (cells n) (target n)).isSome=true ∧
    (Work.measure (cells n) (target n)).work≤64*(n+3)^4 := by
  have w:=Work.empty_bound (cells n) (target n) (empty n (target n))
  rw [cell_count] at w
  exact ⟨(complete (cells n) (target n)).mpr (reachable_target n),w.trans_eq (by ring)⟩

end PhysicalPnp.ClauseSyndrome.Quotient.Fork
