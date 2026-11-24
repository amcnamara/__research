import PhysicalPnp.FixedProgramTable

/-! A finite programmable board with raw four-symbol inputs, a truth
table for the original loader, a radius-one rule, and a Boolean readout.
Only the input marks and the three source tables contribute data bits. -/
namespace PhysicalPnp.FixedProgram.Table

open PhysicalPnp.FixedProgram

def image (R : Rule (Fin k)) (load : Fin 2→Fin 4→Fin k) (read : Fin k→Bool)
    (source : Fin n→Fin 4) : Name k n→Bool :=
  Sum.elim (fun _=>false) (Sum.elim read (Sum.elim (fun (o,m,s)=>decide (load o m=s))
    (Sum.elim (fun (j,m)=>decide (source j=m)) (Sum.elim
      (fun (abc,s)=>decide (R abc.1 abc.2.1 abc.2.2=s)) (fun _=>false)))))

def Static (reference mem : Name k n→Bool) : Prop :=
  ∀i,(∀j,i≠row 0 j) → (∀j,i≠row 1 j) → mem i=reference i

def loadTerms (origin : Fin n→Fin 2) (p : Spot k n) : List (List (Name k n)) :=
  (List.finRange 4).map fun m=>[markBit p.1 m,loadBit (origin p.1) m p.2]

def loadProgram (k : ℕ) (origin : Fin n→Fin 2) :=
  batch (page 0) (loadTerms origin) (enum (spots k n))

private theorem fresh_load (origin : Fin n→Fin 2) (i j : Spot k n) (arm : List (Name k n))
    (mem : arm∈loadTerms origin i) : page 0 j∉arm := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  simp [page,row,loadBit,markBit]

theorem loadProgram_result (R : Rule (Fin k)) (load : Fin 2→Fin 4→Fin k) (read : Fin k→Bool)
    (source : Fin n→Fin 4) (origin : Fin n→Fin 2) :
    let raw := image R load read source
    let loaded := (evaluate (loadProgram k origin) ⟨false,raw⟩).mem
    Loaded R (fun j=>load (origin j) (source j)) loaded ∧ Static raw loaded := by
  let raw := image R load read source
  have batch_ := batch_result (page 0) (loadTerms origin) (enum (spots k n))
    (fresh_load origin) (⟨false,raw⟩ : Bank _)
  have same : Static raw (evaluate (loadProgram k origin) ⟨false,raw⟩).mem :=
    fun i outside _=>batch_.2 i (fun j _=>outside j)
  refine ⟨⟨fun abc s => same _ (by simp [row,tableBit]) (by simp [row,tableBit]),fun p=>?_⟩,same⟩
  refine (batch_.1 p (mem_enum _ _)).trans (Bool.eq_iff_iff.mpr ?_)
  rw [loadTerms,List.any_map,List.any_eq_true,decide_eq_true_eq]
  have pins (m : Fin 4) : [markBit p.1 m,loadBit (origin p.1) m p.2].all raw=true ↔
      source p.1=m ∧ load (origin p.1) m=p.2 := by
    change (decide (source p.1=m) && (decide (load (origin p.1) m=p.2) && true))=true ↔ _
    simp
  constructor
  · rintro ⟨m,_,hit⟩
    obtain ⟨hm,hv⟩ := (pins m).mp hit
    exact hm ▸ hv.symm
  · intro hit
    exact ⟨source p.1,List.mem_finRange _,(pins _).mpr ⟨rfl,hit.symm⟩⟩

def graphRun (R : Rule (Fin k)) (left right : Fin n→Fin n) (u : Fin n→Fin k) : ℕ→Fin n→Fin k
  | 0 => u
  | t+1 => nextState R left right (graphRun R left right u t)

def cycles (k : ℕ) (left right : Fin n→Fin n) : ℕ→List (Access (Name k n))
  | 0 => []
  | t+1 => cycles k left right t ++ round k left right

theorem cycles_length (k : ℕ) (left right : Fin n→Fin n) (t : ℕ) :
    (cycles k left right t).length=t*(round k left right).length := by
  induction t with
  | zero => simp [cycles]
  | succ t ih => simp [cycles,ih,Nat.succ_mul]

theorem cycles_result (R : Rule (Fin k)) (left right : Fin n→Fin n) (u : Fin n→Fin k)
    (v : Name k n→Bool) (b : Bank (Name k n)) (h : Loaded R u b.mem) (static : Static v b.mem)
    (t : ℕ) :
    let after := (evaluate (cycles k left right t) b).mem
    Loaded R (graphRun R left right u t) after ∧ Static v after := by
  induction t with
  | zero => exact ⟨h,static⟩
  | succ t ih =>
    dsimp only at ih ⊢
    rw [cycles,evaluate_append]
    have next := round_result R left right (graphRun R left right u t) _ ih.1
    exact ⟨next.1,fun i old new_ => (next.2 i old new_).trans (ih.2 i old new_)⟩

def observer (k : ℕ) (j : Fin n) : Equation (Name k n) :=
  ⟨output,(List.finRange k).map (fun s=>[row 0 (j,s),readBit s])⟩

theorem observer_result (R : Rule (Fin k)) (read : Fin k→Bool) (j : Fin n) (u : Fin n→Fin k)
    (b : Bank (Name k n)) (h : Loaded R u b.mem) (reads : ∀s,b.mem (readBit s)=read s) :
    (evaluate (observer k j).code b).mem output=read (u j) := by
  rw [Equation.correct]
  · change Function.update b.mem output _ output=_
    rw [Function.update_self]
    apply Bool.eq_iff_iff.mpr
    simp [Equation.value,observer,List.any_eq_true,h.states,reads]
  · intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    simp [observer,output,row,readBit]

def instructions (k : ℕ) (origin : Fin n→Fin 2) (left right : Fin n→Fin n)
    (t : ℕ) (j : Fin n) := loadProgram k origin ++ cycles k left right t ++ (observer k j).code

theorem logical (R : Rule (Fin k)) (load : Fin 2→Fin 4→Fin k) (read : Fin k→Bool)
    (source : Fin n→Fin 4) (origin : Fin n→Fin 2) (left right : Fin n→Fin n) (t : ℕ) (j : Fin n) :
    (evaluate (instructions k origin left right t j) ⟨false,image R load read source⟩).mem output =
      read (graphRun R left right (fun i=>load (origin i) (source i)) t j) := by
  have initial := loadProgram_result R load read source origin
  have work := cycles_result R left right _ _ _ initial.1 initial.2 t
  rw [instructions,evaluate_append,evaluate_append]
  apply observer_result R read j _ _ work.1
  exact fun s=>work.2 _ (by simp [readBit,row]) (by simp [readBit,row])

def accessBudget (k n t : ℕ) := 22*(n*k)+t*roundCost k n+(2+5*k)

theorem instruction_bound (k : ℕ) (origin : Fin n→Fin 2) (left right : Fin n→Fin n)
    (t : ℕ) (j : Fin n) : (instructions k origin left right t j).length≤accessBudget k n t := by
  have init := batch_bound (page 0) (loadTerms origin) (enum (spots k n)) 2 4
    (by intro i _ arm h; obtain ⟨_,_,rfl⟩:=List.mem_map.mp h; exact le_rfl)
    (by intro i _; simp [loadTerms])
  have obs := (observer k j).cost 2 (by intro r h; obtain ⟨_,_,rfl⟩:=List.mem_map.mp h; exact le_rfl)
  have runs := Nat.mul_le_mul_left t (round_cost k left right)
  change (loadProgram k origin ++ cycles k left right t ++ (observer k j).code).length ≤ _
  rw [List.length_append,List.length_append,cycles_length]
  simp only [length_enum] at init
  rw [show (observer k j).rows.length=k by simp [observer]] at obs
  unfold accessBudget loadProgram
  omega

end PhysicalPnp.FixedProgram.Table
