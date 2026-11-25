import PhysicalPnp.RobustBoundaryTurns

/-! The rational data on a sector are six vertex triples. Barycentric weights
of its triangular cross-section are (1-r), r(1-u), ru. In these coordinates
the displayed field is affine throughout each triangular prism and therefore
on every tetrahedron of its usual subdivision. -/
namespace PhysicalPnp.RobustBoundary.Turns
open scoped unitInterval

def corner (j : Fin 4) : ℤ × ℤ :=
  match j with
  | 0 => (1,-1)
  | 1 => (1,1)
  | 2 => (-1,1)
  | 3 => (-1,-1)

def firstCorner (s : Bool) (j : Fin 4) : ℤ × ℤ :=
  match j with
  | 0 => (1,-1)
  | 1 => if s then (1,1) else (-1,-1)
  | 2 => (-1,1)
  | 3 => if s then (-1,-1) else (1,1)

def lastCorner (s : Bool) (j : Fin 4) : ℤ × ℤ :=
  match j with
  | 0 => if s then (1,1) else (-1,-1)
  | 1 => (-1,1)
  | 2 => if s then (-1,-1) else (1,1)
  | 3 => (1,-1)

abbrev Triple := ℤ × ℤ × ℤ

def records (s : Bool) (j : Fin 4) : List Triple :=
  let a := firstCorner s j
  let b := lastCorner s j
  [(0,0,-1),(a.1,a.2,-1),(b.1,b.2,-1),(0,0,1),(a.1,a.2,1),(b.1,b.2,1)]

theorem interpolation (s : Bool) (j : Fin 4) (u : I) :
    Square.path (angle s j u)=
      ((1-(u:ℝ))*(firstCorner s j).1+u*(lastCorner s j).1,
       (1-(u:ℝ))*(firstCorner s j).2+u*(lastCorner s j).2) := by
  rw [local_path]
  cases s <;> fin_cases j <;> apply Prod.ext <;>
    norm_num [Square.segment,along,quarter,firstCorner,lastCorner,corner,unitInterval.coe_symm_eq] <;> ring

theorem affine_prism (d : Fin (m+1) → Bool) (e : Sector m) (u r z : I) :
    field d (chart (next m) e (vertex u r z)) =
      let a := firstCorner (d e.1) e.2
      let b := lastCorner (d e.1) e.2
      vector ((r*(1-(u:ℝ)))*a.1+(r*u)*b.1) ((r*(1-(u:ℝ)))*a.2+(r*u)*b.2) (2*(z:ℝ)-1) := by
  simp only [field_chart,sectorField,vertex,interpolation,Prod.fst,Prod.snd]
  simp only [mul_add,mul_assoc]

theorem record_count (s : Bool) (j : Fin 4) : (records s j).length=6 := rfl

theorem values (s : Bool) (j : Fin 4) (v : Triple) (h : v∈records s j) :
    |v.1|≤1 ∧ |v.2.1|≤1 ∧ |v.2.2|=1 := by
  revert v
  cases s <;> fin_cases j <;> decide

end PhysicalPnp.RobustBoundary.Turns
