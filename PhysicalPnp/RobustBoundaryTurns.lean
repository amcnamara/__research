import PhysicalPnp.RobustBoundaryFan
import PhysicalPnp.RobustBoundarySquare

/-! An explicitly signed list of clockwise and counterclockwise full turns
around the same apex. Every sector has the same finite rational square
geometry. The angular boundary signs select its orientation. -/
namespace PhysicalPnp.RobustBoundary.Turns
open scoped unitInterval BigOperators

abbrev Sector (m : ℕ) := Fin (m+1) × Fin 4

def next (m : ℕ) : Equiv.Perm (Sector m) where
  toFun p := (if p.2=3 then p.1+1 else p.1,p.2+1)
  invFun p := (if p.2=0 then p.1-1 else p.1,p.2-1)
  left_inv := by
    rintro ⟨i,j⟩
    fin_cases j <;> simp +decide
  right_inv := by
    rintro ⟨i,j⟩
    fin_cases j <;> simp +decide

def direction (s : Bool) : ℤ := if s then 1 else -1

def angle (s : Bool) (j : Fin 4) (u : ℝ) : ℝ :=
  if s then j.val+u else -(j.val+u)

def quarter (s : Bool) (j : Fin 4) : Fin 4 :=
  if s then j else ⟨3-j.val,by omega⟩

def along (s : Bool) (u : I) : I := if s then u else unitInterval.symm u

theorem local_path (s : Bool) (j : Fin 4) (u : I) :
    Square.path (angle s j u)=Square.segment (quarter s j) (along s u) := by
  cases s
  · rw [← Square.period]
    convert Square.on_segment (quarter false j) (along false u) using 2
    simp only [angle,quarter,along,Bool.false_eq_true,if_false,unitInterval.coe_symm_eq]
    rw [Nat.cast_sub (by omega : j.val≤3)]
    push_cast
    ring
  · exact Square.on_segment j u

def edge (s : Bool) (j : Fin 4) : Edge :=
  match quarter s j with
  | 0 => .vertical true (!s) s
  | 1 => .horizontal true
  | 2 => .vertical false s (!s)
  | 3 => .horizontal false

def degree (d : Fin (m+1) → Bool) : ℤ := ∑ i,direction (d i)

theorem sum_charge (d : Fin (m+1) → Bool) :
    (∑ e : Sector m, (edge (d e.1) e.2).charge)=degree d := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_four]
  simp only [Prod.fst,Prod.snd]
  cases d i <;> decide

def vector (x y z : ℝ) : Fin 3 → ℝ := fun i => if i=0 then x else if i=1 then y else z

theorem continuous_vector {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => vector (a x) (b x) (c x)) := by
  apply continuous_pi
  intro i
  by_cases h : i=0
  · simpa [vector,h] using ha
  by_cases h' : i=1
  · simpa [vector,h,h'] using hb
  · simpa [vector,h,h'] using hc

@[simp] theorem axis_one : ((1:I):ℝ)=1 := rfl
@[simp] theorem axis_zero : ((0:I):ℝ)=0 := rfl

noncomputable def sectorField (d : Fin (m+1) → Bool) (e : Sector m) (p : Point) : Fin 3 → ℝ :=
  let v := Square.path (angle (d e.1) e.2 p.1)
  vector (p.2.1*v.1) (p.2.1*v.2) (2*(p.2.2:ℝ)-1)

private theorem angular_seam (d : Fin (m+1) → Bool) (e : Sector m) :
    Square.path (angle (d e.1) e.2 1)=Square.path (angle (d ((next m e).1)) ((next m e).2) 0) := by
  rcases e with ⟨i,j⟩
  fin_cases j <;> simp +decide [next,angle] <;> split_ifs <;>
    norm_num <;> first | rfl | simpa using Square.period 0 | simpa using (Square.period (-4)).symm

private theorem glued (d : Fin (m+1) → Bool) :
    ∀ a b, Glue (next m) a b → sectorField d a.1 a.2=sectorField d b.1 b.2 := by
  rintro _ _ (⟨e,u,v,z⟩|⟨e,r,z⟩)
  · simp [sectorField,vertex]
  · simp only [sectorField,vertex,axis_one,axis_zero,angular_seam]

noncomputable def field (d : Fin (m+1) → Bool) : Fan (next m) → Fin 3 → ℝ :=
  Quot.lift (fun p => sectorField d p.1 p.2) (glued d)

@[simp] theorem field_chart (d : Fin (m+1) → Bool) (e : Sector m) (p : Point) :
    field d (chart (next m) e p)=sectorField d e p := rfl

theorem continuous_field (d : Fin (m+1) → Bool) : Continuous (field d) := by
  apply continuous_quot_lift
  apply continuous_prod_of_discrete_left.mpr
  intro e
  have ang : Continuous (fun p : Point => angle (d e.1) e.2 p.1) := by
    cases d e.1 <;> unfold angle <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have xy := Square.continuous_path.comp ang
  apply continuous_vector
  · exact (by fun_prop : Continuous fun p : Point => (p.2.1:ℝ)).mul xy.fst
  · exact (by fun_prop : Continuous fun p : Point => (p.2.1:ℝ)).mul xy.snd
  · fun_prop

private theorem wall_values (d : Fin (m+1) → Bool) (e : Sector m) :
    (edge (d e.1) e.2).WallValues
      (fun u z => field d (chart (next m) e (vertex u 1 z))) := by
  simp only [field_chart,sectorField,vertex,axis_one,one_mul,local_path]
  rcases e with ⟨i,j⟩
  dsimp only
  cases d i <;> fin_cases j <;> norm_num [edge,quarter,along,Square.segment,vector,
    Edge.WallValues,signed,unitInterval.coe_symm_eq]

/-- Nonzero signed winding of any magnitude forces a root under every
continuous perturbation of radius one half. -/
theorem robust_of_degree (d : Fin (m+1) → Bool) (h : degree d ≠ 0) :
    Robust (field d) (1/2) := by
  apply robust_of_charge (next m) (fun e => edge (d e.1) e.2) (field d) (wall_values d)
  · intro e u r
    norm_num [sectorField,vertex,vector,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  · intro e u r
    norm_num [sectorField,vertex,vector,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  · simpa only [sum_charge] using h

end PhysicalPnp.RobustBoundary.Turns
