import PhysicalPnp.IncidenceBagFormulaBoundary

/-! One component with a boundary clause per vertex realizes exactly the
independent sets of an input graph. Joining k copies, with disjoint private
variables, realizes the induced subgraphs that admit k colors. -/
namespace PhysicalPnp.IncidenceBag.Color

open Std.Sat

abbrev Edges (n : ℕ) := List (Fin n × Fin n)

def Independent (edges : Edges n) (a : Bits n) :=
  ∀ e ∈ edges, a e.1=true → a e.2=true → False

def constraints (edges : Edges n) : CNF (Fin n) :=
  edges.map (fun (i,j) => [(i,false),(j,false)])

theorem local_test (edges : Edges n) (a : Bits n) :
    (constraints edges).eval a=true ↔ Independent edges a := by
  induction edges with
  | nil => simp [constraints,Independent]
  | cons e es ih =>
    change (CNF.Clause.eval a [(e.1,false),(e.2,false)] && (constraints es).eval a)=true ↔ _
    rw [Bool.and_eq_true,ih]
    cases x:a e.1 <;> cases y:a e.2 <;> simp [CNF.Clause.eval,Independent,x,y]

private def pins (t : Tree n 0) : (k : ℕ) → (Fin k → Fin n) → Tree n k
  | 0,_ => t
  | k+1,f => .literal (f 0) 0 true (.newClause (pins t k (Fin.tail f)))

private theorem add_pin (t : Tree n c) (a : Bits n) (f : Bits (c+1)) (i : Fin n) :
    (a,f) ∈ (Tree.literal i 0 true t.newClause).table ↔
      (a,tailBits f) ∈ t.table ∧ f 0=a i := by
  have markHead (g : Bits c) :
      mark (consBit false g) 0 (a i == true)=consBit (a i) g := by
    funext j
    cases j using Fin.cases with
    | zero => simp [mark]
    | succ j => simp [mark,consBit,Function.update_of_ne (Fin.succ_ne_zero j)]
  constructor
  · intro h
    obtain ⟨⟨b,g⟩,introduced,eq⟩ := Finset.mem_image.mp h
    obtain ⟨⟨v,r⟩,old,same⟩ := Finset.mem_image.mp introduced
    cases same
    change (v,mark (consBit false r) 0 (v i == true))=(a,f) at eq
    rcases Prod.mk.inj eq with ⟨rfl,shown⟩
    rw [markHead] at shown
    exact shown ▸ ⟨old,rfl⟩
  · rintro ⟨mem,first⟩
    refine Finset.mem_image.mpr ⟨(a,consBit false (tailBits f)),Finset.mem_image.mpr ⟨_,mem,rfl⟩,?_⟩
    exact Prod.ext rfl ((markHead _).trans (by rw [←first,cons_tail]))

private theorem pins_mem (t : Tree n 0) (k : ℕ) (order : Fin k → Fin n) (a : Bits n) (f : Bits k) :
    (a,f) ∈ (pins t k order).table ↔ (a,nilBits) ∈ t.table ∧ f=a ∘ order := by
  induction k with
  | zero => simp [pins,Subsingleton.elim f nilBits,Subsingleton.elim (a ∘ order) nilBits]
  | succ k ih =>
    rw [pins,add_pin,ih]
    constructor
    · rintro ⟨⟨old,tail⟩,head⟩
      refine ⟨old,funext (fun i => Fin.cases head (fun j => congrFun tail j) i)⟩
    · rintro ⟨old,rfl⟩
      exact ⟨⟨old,rfl⟩,rfl⟩

def component (edges : Edges n) : Tree 0 n :=
  Formula.closeVars n (pins (Formula.rows n (constraints edges)) n id)

theorem component_mem (edges : Edges n) (f : Bits n) :
    (nilBits,f) ∈ (component edges).table ↔ Independent edges f := by
  simp only [component,Formula.closed_variables,pins_mem,Formula.rows_mem,Function.comp_id,local_test]
  exact ⟨fun ⟨_,ok,e⟩ => e ▸ ok,fun ok => ⟨_,ok,rfl⟩⟩

private def empty : (n : ℕ) → Tree 0 n
  | 0 => .leaf
  | n+1 => (empty n).newClause

private theorem empty_table (n : ℕ) : (empty n).table={(nilBits,fun _ => false)} := by
  induction n with
  | zero =>
    change {(nilBits,nilBits)} = _
    apply congrArg (fun r : Row 0 0 => ({r} : Finset (Row 0 0)))
    exact Subsingleton.elim ..
  | succ n ih =>
    simp only [empty,Tree.table,ih,Finset.image_singleton]
    apply congrArg _
    refine Prod.ext rfl (funext fun i => ?_)
    cases i using Fin.cases <;> rfl

def layers (edges : Edges n) : ℕ → Tree 0 n
  | 0 => empty n
  | k+1 => .join (component edges) (layers edges k)

private theorem join_mem (l r : Tree 0 n) (f : Bits n) :
    (nilBits,f)∈(l.join r).table ↔ ∃ left right,
      (nilBits,left)∈l.table ∧ (nilBits,right)∈r.table ∧ f=mergeBits left right := by
  constructor
  · intro h
    obtain ⟨⟨⟨a,p⟩,b,q⟩,pair,eq⟩:=Finset.mem_image.mp h
    obtain ⟨lp,rq⟩:=Finset.mem_product.mp (Finset.mem_filter.mp pair).1
    exact ⟨p,q,(Subsingleton.elim a nilBits) ▸ lp,(Subsingleton.elim b nilBits) ▸ rq,
      (congrArg Prod.snd eq).symm⟩
  · rintro ⟨p,q,lp,rq,rfl⟩
    exact Finset.mem_image.mpr ⟨((nilBits,p),(nilBits,q)),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨lp,rq⟩,rfl⟩,rfl⟩

def UnionOf (edges : Edges n) (k : ℕ) (f : Bits n) :=
  ∃ sets : Fin k → Bits n, (∀ j, Independent edges (sets j)) ∧
    ∀ i, f i=true ↔ ∃ j, sets j i=true

theorem layer_rows (edges : Edges n) (k : ℕ) (f : Bits n) :
    (nilBits,f)∈(layers edges k).table ↔ UnionOf edges k f := by
  induction k generalizing f with
  | zero =>
    simp only [layers,empty_table,Finset.mem_singleton,Prod.mk.injEq,true_and,UnionOf]
    constructor
    · rintro rfl; exact ⟨Fin.elim0,fun j => j.elim0,by simp⟩
    · rintro ⟨s,_,h⟩
      funext i
      exact Bool.eq_false_iff.mpr (fun on => let ⟨j,_⟩ := (h i).mp on; Fin.elim0 j)
  | succ k ih =>
    rw [layers,join_mem]
    constructor
    · rintro ⟨p,q,left,right,rfl⟩
      obtain ⟨s,ok,union⟩:=(ih q).mp right
      refine ⟨Fin.cons p s,Fin.forall_fin_succ.mpr ⟨(component_mem ..).mp left,ok⟩,fun i => ?_⟩
      simp [mergeBits,Fin.exists_fin_succ,union]
    · rintro ⟨s,ok,union⟩
      classical
      let q : Bits n:=fun i => decide (∃ j : Fin k,s j.succ i=true)
      have tailRows : UnionOf edges k q := ⟨Fin.tail s,fun j => ok j.succ,fun i => by simp [q,Fin.tail]⟩
      refine ⟨s 0,q,(component_mem ..).mpr (ok 0),(ih q).mpr tailRows,funext fun i => ?_⟩
      apply Bool.eq_iff_iff.mpr
      simpa [q,mergeBits,Fin.exists_fin_succ] using union i

/-- A proper coloring of the vertices actually requested at the boundary.
An empty request and a palette of size zero are both allowed. -/
def Colorable (edges : Edges n) (k : ℕ) (f : Bits n) :=
  ∃ color : (i : Fin n) → f i=true → Fin k, ∀ e ∈ edges, ∀ hi hj, color e.1 hi ≠ color e.2 hj

theorem colorable_iff (edges : Edges n) (k : ℕ) (f : Bits n) :
    (nilBits,f)∈(layers edges k).table ↔ Colorable edges k f := by
  classical
  rw [layer_rows]
  constructor
  · rintro ⟨s,ok,union⟩
    let color := fun (i : Fin n) (h : f i=true) => Classical.choose ((union i).mp h)
    have member (i : Fin n) (h : f i=true) : s (color i h) i=true := Classical.choose_spec ((union i).mp h)
    refine ⟨color,fun e edge hi hj eq => ?_⟩
    exact ok _ e edge ((eq ▸ member e.1 hi) : s (color e.2 hj) e.1=true) (member e.2 hj)
  · rintro ⟨color,ok⟩
    let s := fun (j : Fin k) (i : Fin n) => decide (∃ h : f i=true, color i h=j)
    refine ⟨s,fun j e edge x y => ?_,fun i => ?_⟩
    · obtain ⟨hx,a⟩:=of_decide_eq_true x
      obtain ⟨hy,b⟩:=of_decide_eq_true y
      exact ok e edge hx hy (a.trans b.symm)
    · simp only [s,decide_eq_true_eq]
      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩

end PhysicalPnp.IncidenceBag.Color
