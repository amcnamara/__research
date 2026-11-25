import PhysicalPnp.IncidenceBagColorSize

/-! Replace each position of a graph by two mutually nonadjacent vertices
and each original bond by its four choices of endpoints. Every induced
colorability question depends only on the OR of the two demand bits at each
position. Odd cycles give a linear two-region chart and an exact linear scan. -/
namespace PhysicalPnp.IncidenceBag.Color.Twins

def numbering (n : ℕ) : (Fin n × Bool) ≃ Fin (n*2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

def site (i : Fin n) (b : Bool) := numbering n (i,b)

def bonds (es : Edges n) : Edges (n*2) := es.flatMap fun (i,j) =>
  [(site i false,site j false),(site i false,site j true),
   (site i true,site j false),(site i true,site j true)]

theorem bond_iff (es : Edges n) (u v : Fin (n*2)) :
    (u,v)∈bonds es ↔ (((numbering n).symm u).1,((numbering n).symm v).1)∈es := by
  obtain ⟨⟨i,a⟩,rfl⟩:=(numbering n).surjective u
  obtain ⟨⟨j,b⟩,rfl⟩:=(numbering n).surjective v
  simp only [Equiv.symm_apply_apply,bonds,List.mem_flatMap]
  constructor
  · rintro ⟨⟨l,r⟩,edge,inList⟩
    simp [site] at inList
    rcases inList with h|h|h|h <;> obtain ⟨⟨rfl,_⟩,rfl,_⟩:=h <;> exact edge
  · intro edge
    exact ⟨(i,j),edge,by cases a <;> cases b <;> simp [site]⟩

def active (f : Bits (n*2)) : Bits n := fun i => f (site i false) || f (site i true)
def pick (f : Bits (n*2)) (i : Fin n) := !(f (site i false))

theorem picked (f : Bits (n*2)) (i : Fin n) : f (site i (pick f i))=active f i := by
  cases e:f (site i false) <;> simp [pick,active,e]

private theorem active_of {f : Bits (n*2)} {u : Fin (n*2)} (on : f u=true) :
    active f (((numbering n).symm u).1)=true := by
  obtain ⟨⟨i,b⟩,rfl⟩:=(numbering n).surjective u
  cases b <;> simp_all [active,site]

theorem colors (es : Edges n) (q : ℕ) (f : Bits (n*2)) :
    Colorable (bonds es) q f ↔ Colorable es q (active f) := by
  constructor
  · rintro ⟨color,ok⟩
    let witness (i : Fin n) (on : active f i=true) := color (site i (pick f i)) ((picked f i).trans on)
    refine ⟨witness,fun ⟨i,j⟩ edge hi hj => ?_⟩
    have present : (site i (pick f i),site j (pick f j))∈bonds es := (bond_iff ..).mpr (by simpa [site] using edge)
    exact ok _ present _ _
  · rintro ⟨color,ok⟩
    refine ⟨fun u on => color _ (active_of on),fun ⟨u,v⟩ edge hi hj => ?_⟩
    exact ok _ ((bond_iff ..).mp edge) _ _

def graph (k : ℕ) := bonds (Cycle.edges k)
def chart (k : ℕ) := layers (graph k) 2
def Hole (f : Bits (n*2)) := ∃ i : Fin n, f (site i false)=false ∧ f (site i true)=false

theorem request (k : ℕ) (f : Bits (Cycle.size k*2)) :
    (nilBits,f)∈(chart k).table ↔ Hole f := by
  rw [chart,colorable_iff,graph,colors,←colorable_iff,Cycle.join_request]
  simp [active,Hole]

def scan (f : Bits (n*2)) : Bool := (List.finRange n).any fun i => !(f (site i false) || f (site i true))

theorem scan_correct (k : ℕ) (f : Bits (Cycle.size k*2)) :
    scan f=true ↔ (nilBits,f)∈(chart k).table := by simp [scan,request,Hole,List.any_eq_true]

theorem length_bonds (es : Edges n) : (bonds es).length=4*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e
    simp [bonds] at ih ⊢
    omega

theorem nodes (k : ℕ) : Formula.nodes (chart k)=50*Cycle.size k+5 := by
  rw [chart,layer_nodes,graph,length_bonds]
  simp [Cycle.edges]
  omega

end PhysicalPnp.IncidenceBag.Color.Twins
