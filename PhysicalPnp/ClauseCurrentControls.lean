import PhysicalPnp.ClauseCurrentReader

/-! Equal-site physical controls. The pentagonal prism uses the same cyclic
order on both rings. The Petersen inner ring visits the pentagram vertices
0,2,4,1,3. Each control has ten vertices, fifteen edges, twenty conservation
rows, thirty physical bit sites and fifteen disjoint forbidden pairs. -/
namespace PhysicalPnp.ClauseCurrent.Rings

def prism : Pos 4→Pos 4 := id
def petersen : Pos 4→Pos 4 := ![0,2,4,1,3]

private def corners (v : Corners E) := [v.1,v.2.1,v.2.2]

/-- Triple rows have distinct edges, each edge has two distinct incident
vertices, and distinct vertices share at most one edge. -/
def simpleCubic [DecidableEq E] (I : Incidence E) : Bool :=
  I.edges.all (fun e=>I.vertices.countP (fun v=>(corners v).contains e)==2) &&
  I.vertices.all (fun v=>decide (corners v).Nodup) &&
  I.vertices.zipIdx.all (fun (v,i)=>(I.vertices.drop (i+1)).all
    (fun w=>decide (((corners v).filter fun e=>(corners w).contains e).length≤1)))

theorem geometry : simpleCubic (graph prism)=true ∧ simpleCubic (graph petersen)=true := by
  set_option maxRecDepth 12000 in decide +kernel

theorem census (r : Pos 4→Pos 4) : (graph r).edges.length=15 ∧
    (graph r).vertices.length=10 ∧ (board (graph r)).equations.length=20 ∧
    (board (graph r)).sensors.length=15 ∧ Fintype.card (Edge 4 × Bool)=30 ∧ (knobs 4).length=729 := by
  obtain ⟨e,v⟩ := graph_size r
  obtain ⟨q,s⟩ := counts (graph r)
  exact ⟨e,v,by omega,by omega,by decide,knob_count 4⟩

private theorem prism_search : (successful prism).length=30 := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 1000000 in decide +kernel

private theorem petersen_search : (successful petersen).length=0 := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 1000000 in decide +kernel

theorem prism_count : Nat.card {x // (board (graph prism)).Accepts x}=30 := (model_count prism).trans prism_search
theorem petersen_count : Nat.card {x // (board (graph petersen)).Accepts x}=0 := (model_count petersen).trans petersen_search

theorem petersen_reject (x : Edge 4 × Bool→Bool) : (board (graph petersen)).check x=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let good : {u // (board (graph petersen)).Accepts u} := ⟨x,(ClauseMatchedPairs.Board.check_iff ..).mp yes⟩
  letI : Nonempty {u // (board (graph petersen)).Accepts u} := ⟨good⟩
  have h : 0<Nat.card {u // (board (graph petersen)).Accepts u} := Nat.card_pos
  rw [petersen_count] at h
  exact (Nat.lt_irrefl _) h

/-- A public closed-form layout on every ordinary prism with circumference
at least two. Read each current directly from its position. -/
def alternate (i : Pos n) : Fin 3 := if i.val=n then 2 else if i.val%2=0 then 0 else 1

private theorem alternating (n : ℕ) (pos : 0<n) (i : Pos n) : alternate (previous i)≠alternate i := by
  apply Fin.cases (motive:=fun i=>alternate (previous i)≠alternate i) _ _ i
  · simp [previous,alternate,Nat.ne_of_lt pos]
  · intro j
    have pre : j.val≠n := Nat.ne_of_lt j.isLt
    by_cases last : j.val+1=n <;> by_cases now : j.val%2=0 <;> by_cases next : (j.val+1)%2=0 <;>
      simp [previous,alternate,pre,last,now,next] <;> omega

private theorem spoke_nz (a b : Fin 3) : add (colour a) (colour b)≠off ↔ a≠b := by
  revert a b; decide +kernel

def prismCurrent (e : Edge n) := if e.1=2 then spoke alternate e.2 else colour (alternate e.2)

theorem prism_layout (n : ℕ) (h : 0<n) : (board (graph (id:Pos n→Pos n))).check (emit prismCurrent)=true := by
  rw [check_iff,read_emit,laws]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨e,i⟩
    unfold prismCurrent
    split
    · exact (spoke_nz ..).mpr (alternating n h i)
    · exact colour_nz _
  · intro i
    simp [prismCurrent,outer,link,spoke]
  · intro i
    simp [prismCurrent,inner,link,spoke]

end PhysicalPnp.ClauseCurrent.Rings
