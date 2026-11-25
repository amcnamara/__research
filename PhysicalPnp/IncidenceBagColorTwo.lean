import PhysicalPnp.IncidenceBagColor
import PhysicalPnp.ClauseFrontierAffine

/-! Two joined independent-set components admit an exact induced-graph reader.
It inspects the public ordered list of edges and materialized demand bits once.
Each induced edge imposes one Boolean XOR equation, with a demanded loop
giving the inconsistent empty-support equation. The reader performs one
Gaussian elimination and emits three bit vectors on success. -/
namespace PhysicalPnp.IncidenceBag.Color.Two
open ClauseLocalAffine (Equation Satisfies holds)
open ClauseLocalAffineWork (Meter)
open scoped symmDiff

/-- Outside the demand, the assigned colors can be arbitrary. -/
def Proper (edges : Edges n) (demand color : Bits n) : Prop :=
  ∀e∈edges,demand e.1=true → demand e.2=true → color e.1≠color e.2

theorem colors_iff (edges : Edges n) (demand : Bits n) :
    Colorable edges 2 demand ↔ ∃color,Proper edges demand color := by
  constructor
  · rintro ⟨assignment,proper⟩
    let color : Bits n := fun i=>if h:demand i=true then finTwoEquiv (assignment i h) else false
    refine ⟨color,fun e he hi hj different=>?_⟩
    exact proper e he hi hj (finTwoEquiv.injective (by simpa [color,hi,hj] using different))
  · rintro ⟨color,proper⟩
    exact ⟨fun i _=>finTwoEquiv.symm (color i),fun e he hi hj eq=>proper e he hi hj (finTwoEquiv.symm.injective eq)⟩

def equation (e : Fin n × Fin n) : Equation n := ({e.1} ∆ {e.2},true)

theorem edge_iff (e : Fin n × Fin n) (x : Bits n) : holds (equation e) x ↔ x e.1≠x e.2 := by
  simp only [equation,holds,ClauseWalsh.parity_symmDiff,ClauseWalsh.parity_singleton]
  cases x e.1 <;> cases x e.2 <;> decide

def induced (d : Vector Bool n) (e : Fin n × Fin n) := d.get e.1 && d.get e.2

/-- In the indexed model an induced row pays for two bit probes, finite-index
comparisons, construction of a support with at most two entries, and list
writes. A skipped row is charged for inspection and both demand probes. -/
def prepare (d : Vector Bool n) : Edges n → Meter (List (Equation n))
  | []=>⟨[],1⟩
  | e::es=>let z:=prepare d es
           if induced d e then ⟨equation e::z.value,z.work+32⟩ else ⟨z.value,z.work+8⟩

theorem prepare_value (d : Vector Bool n) (edges : Edges n) :
    (prepare d edges).value=(edges.filter (induced d)).map equation := by
  induction edges with
  | nil=>rfl
  | cons e es ih=>cases h:induced d e <;> simp [prepare,h,ih]

theorem prepare_work (d : Vector Bool n) (edges : Edges n) : (prepare d edges).work ≤ 32*edges.length+1 := by
  induction edges with
  | nil=>rfl
  | cons e es ih=>simp only [prepare,List.length_cons,Nat.mul_succ]; split <;> dsimp <;> omega

theorem rows_spec (edges : Edges n) (d : Vector Bool n) (color : Bits n) :
    Satisfies (prepare d edges).value color ↔ Proper edges d.get color := by
  rw [prepare_value]
  simp only [Satisfies,Proper,List.mem_map,List.mem_filter,induced,Bool.and_eq_true]
  constructor
  · intro h e he hi hj
    exact (edge_iff e color).mp (h _ ⟨e,⟨he,hi,hj⟩,rfl⟩)
  · intro h eq he
    obtain ⟨e,⟨edge,hi,hj⟩,rfl⟩:=he
    exact (edge_iff e color).mpr (h e edge hi hj)

def classBit (d color : Bits n) (b : Bool) : Bits n := fun i=>d i && (color i==b)

private theorem independent_class (edges : Edges n) (d color : Bits n) (good : Proper edges d color)
    (b : Bool) : Independent edges (classBit d color b) := by
  intro e edge hi hj
  simp only [classBit,Bool.and_eq_true,beq_iff_eq] at hi hj
  exact good e edge hi.1 hj.1 (hi.2.trans hj.2.symm)

structure Witness (n : ℕ) where
  color : Vector Bool n
  first : Vector Bool n
  second : Vector Bool n
  deriving Repr

def paint (d c : Vector Bool n) : Witness n :=
  ⟨c,Vector.ofFn (classBit d.get c.get false),Vector.ofFn (classBit d.get c.get true)⟩

private theorem read_ofFn (f : Bits n) : (Vector.ofFn f).get=f := by funext i; simp [Vector.get]

def report (edges : Edges n) (demand : Vector Bool n) : Meter (Option (Witness n)) :=
  let rows:=prepare demand edges
  let fit:=ClauseLocalAffineWork.candidateReport rows.value
  let out:=fit.value.map (paint demand)
  ⟨out,rows.work+fit.work+(if fit.value.isSome then 12*n+4 else 1)⟩

def solve (edges : Edges n) (demand : Vector Bool n) := (report edges demand).value

private theorem found {edges : Edges n} {d : Vector Bool n} {w : Witness n} (hit : solve edges d=some w) :
    ∃c,Proper edges d.get c.get ∧ paint d c=w := by
  obtain ⟨c,fit,rfl⟩:=Option.map_eq_some_iff.mp hit
  exact ⟨c,(rows_spec edges d c.get).mp (ClauseFrontierAffine.gaussian_sound fit),rfl⟩

/-- The output supplies a color, two disjoint independent sets, and their
exact union on the original named vertices. -/
theorem sound (edges : Edges n) (d : Vector Bool n) (w : Witness n) (hit : solve edges d=some w) :
    Proper edges d.get w.color.get ∧ Independent edges w.first.get ∧ Independent edges w.second.get ∧
    mergeBits w.first.get w.second.get=d.get ∧ ∀i,¬(w.first.get i=true ∧ w.second.get i=true) := by
  obtain ⟨c,good,rfl⟩:=found hit
  simp only [paint,read_ofFn]
  refine ⟨good,independent_class edges _ _ good false,independent_class edges _ _ good true,?_,?_⟩
  · funext i; cases h:d.get i <;> cases v:c.get i <;> simp [classBit,mergeBits,h,v]
  · intro i; cases h:d.get i <;> cases v:c.get i <;> simp [classBit,h,v]

/-- Every target row is decided without constructing a component table. -/
theorem complete (edges : Edges n) (d : Vector Bool n) :
    (solve edges d).isSome=true ↔ (nilBits,d.get)∈(layers edges 2).table := by
  rw [colorable_iff,colors_iff]
  constructor
  · intro yes
    obtain ⟨w,h⟩:=Option.isSome_iff_exists.mp yes
    exact ⟨w.color.get,(sound edges d w h).1⟩
  · rintro ⟨c,good⟩
    obtain ⟨u,eq⟩:=ClauseFrontierAffine.gaussian_complete ((rows_spec edges d c).mpr good)
    change ((ClauseFrontierAffine.gaussian (prepare d edges).value).map (paint d)).isSome=true
    rw [eq]; rfl

/-- Indexed elementary work includes equation assembly, pivoting, consistency
checks, back-substitution, and the two emitted independent-set arrays. -/
def budget (n m : ℕ) := 32*m+1+ClauseLocalAffineWork.gaussianBound n m+(12*n+4)

theorem work (edges : Edges n) (d : Vector Bool n) : (report edges d).work ≤ budget n edges.length := by
  have size : (prepare d edges).value.length ≤ edges.length := by
    rw [prepare_value,List.length_map]; exact List.length_filter_le ..
  have fit:=(ClauseLocalAffineWork.gaussian_work (prepare d edges).value).trans
    (ClauseLocalAffineWork.gaussian_mono n size)
  have rows:=prepare_work d edges
  unfold report budget; dsimp only; split <;> omega

theorem no_iff (edges : Edges n) (d : Vector Bool n) :
    solve edges d=none ↔ (nilBits,d.get)∉(layers edges 2).table := by
  rw [← complete]; cases solve edges d <;> simp

theorem polynomial (n m : ℕ) : budget n m ≤ 100*(n+m+1)^4 := by
  unfold budget ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  ring_nf
  omega

end PhysicalPnp.IncidenceBag.Color.Two
