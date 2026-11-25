import PhysicalPnp.RobustBoundaryFan
import PhysicalPnp.CubeFaceZero

/-! A connected rectangular solid with one folded coordinate. Two opposite
local charges persist under arbitrary continuous perturbations although their
total on the actual outside boundary is zero at every mesh resolution. -/
namespace PhysicalPnp.RobustBoundary.Cancellation
open scoped unitInterval BigOperators
open CubeFaceZero (Cube coordinate)

noncomputable def field (p : Point) (i : Fin 3) : ℝ :=
  if i=0 then 4*|(p.1:ℝ)-1/2|-1 else if i=1 then 2*(p.2.1:ℝ)-1 else 2*(p.2.2:ℝ)-1

theorem continuous_field : Continuous field := by
  apply continuous_pi
  intro i
  by_cases hx : i=0
  · simp only [field,hx,if_true]; fun_prop
  by_cases hy : i=1
  · simpa only [field,if_neg hx,if_pos hy] using (by fun_prop : Continuous fun a : Point => 2*(a.2.1:ℝ)-1)
  · simpa only [field,if_neg hx,if_neg hy] using (by fun_prop : Continuous fun a : Point => 2*(a.2.2:ℝ)-1)

private noncomputable def half (right : Bool) (t : I) : I :=
  ⟨((if right then 1 else 0)+(t:ℝ))/2, by cases right <;> simp <;> linarith [t.2.1],
    by cases right <;> simp <;> linarith [t.2.2]⟩

private noncomputable def place (right : Bool) (x : Cube 3) : Point :=
  (half right (coordinate x 0),coordinate x 1,coordinate x 2)

private theorem place_cont (right : Bool) : Continuous (place right) := by
  have hh : Continuous (half right) := by unfold half; fun_prop
  exact (hh.comp (CubeFaceZero.continuous_coordinate 0)).prodMk
    ((CubeFaceZero.continuous_coordinate 1).prodMk (CubeFaceZero.continuous_coordinate 2))

private noncomputable def oriented (g : Field) (r : Bool) (x : Cube 3) (i : Fin 3) : ℝ :=
  if !r && (i==0) then -g (place r x) i else g (place r x) i

private theorem half_zero (g : Field) (hg : Continuous g) (near : ∀ p i, |g p i-field p i|≤1/2)
    (r : Bool) : ∃ x, g (place r x)=0 := by
  have cont : Continuous (oriented g r) := by
    apply continuous_pi
    intro i
    unfold oriented
    split_ifs
    · exact ((continuous_apply i).comp (hg.comp (place_cont r))).neg
    · exact (continuous_apply i).comp (hg.comp (place_cont r))
  have faces (x : Cube 3) (i : Fin 3) (s : Bool) (bound : x.1 i=if s then 1 else 0) :
      if s then 0 ≤ oriented g r x i else oriented g r x i ≤ 0 := by
    have nn := abs_le.mp (near (place r x) i)
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> cases r <;> cases s <;>
      norm_num at bound <;>
      norm_num [oriented,place,half,coordinate,field,bound,show (1:Fin 3)≠0 by decide,
        show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,abs_of_nonneg] at nn ⊢ <;>
      linarith
  obtain ⟨x,zero⟩ := CubeFaceZero.face_zero (oriented g r) cont
    (fun x i b => faces x i false b) (fun x i b => faces x i true b)
  refine ⟨x,funext fun i => ?_⟩
  have h := congrFun zero i
  simp only [oriented,Pi.zero_apply] at h
  split_ifs at h <;> simpa using h

/-- The two zeros are distinct because the midway cross-section has first
coordinate strictly negative for every allowed perturbation. -/
theorem two_zeros (g : Field) (hg : Continuous g) (near : ∀ p i, |g p i-field p i|≤1/2) :
    ∃ p q : Point, (p.1:ℝ)<1/2 ∧ 1/2<(q.1:ℝ) ∧ g p=0 ∧ g q=0 := by
  obtain ⟨x,hx⟩ := half_zero g hg near false
  obtain ⟨y,hy⟩ := half_zero g hg near true
  have middle (p : Point) (zero : g p=0) : (p.1:ℝ)≠1/2 := by
    intro eq
    have h := near p 0
    rw [zero] at h
    norm_num [field,eq] at h
  refine ⟨place false x,place true y,lt_of_le_of_ne ?_ (middle _ hx),
    lt_of_le_of_ne ?_ (middle _ hy).symm,hx,hy⟩
  · change (0+x.1 0)/2≤1/2
    have bound : x.1 0 ≤ (1:ℝ) := x.2.2 0
    linarith
  · change 1/2≤(1+y.1 0)/2
    have bound : (0:ℝ) ≤ y.1 0 := y.2.1 0
    linarith

private theorem oriented_box (p : Grid) (n : ℕ) (a b : ℤ)
    (xlo : ∀ j k, p 0 j k 0=a) (xhi : ∀ j k, p n j k 0=b)
    (ylo : ∀ i k, p i 0 k 1=0) (yhi : ∀ i k, p i n k 1=1)
    (zlo : ∀ i j, p i j 0 2=0) (zhi : ∀ i j, p i j n 2=1) :
    box p n n n=b-a := by
  have front := plane_vertical (p 0) n a 0 1 xlo (ylo 0) (yhi 0) (zlo 0) (zhi 0)
  have back := plane_vertical (p n) n b 0 1 xhi (ylo n) (yhi n) (zlo n) (zhi n)
  have y₀ (i k : ℕ) : faceY p i 0 k=0 := by simp [faceY,face,tri,ylo]
  have y₁ (i k : ℕ) : faceY p i n k=0 := by simp [faceY,face,tri,yhi]
  have z₀ (i j : ℕ) : faceZ p i j 0=0 := by simp [faceZ,face,tri,zlo]
  have z₁ (i j : ℕ) : faceZ p i j n=0 := by simp [faceZ,face,tri,zhi]
  rw [box_boundary]
  simp only [y₀,y₁,z₀,z₁,sub_self,Finset.sum_const_zero,sub_zero,add_zero,Finset.sum_sub_distrib]
  change plane (p n) n-plane (p 0) n=b-a
  rw [front,back]; ring

/-- Every exterior triangulation gives two equal fluxes through the opposite
first-coordinate faces. All four other faces have zero charge. -/
theorem net_zero (g : Field) (near : ∀ p i, |g p i-field p i|≤1/2)
    (n : ℕ) (hn : 0<n) : box (sample g n) n n n=0 := by
  let p := sample g n
  have xlo (j k : ℕ) : p 0 j k 0=1 := by
    simp only [p,sample,coord_zero]
    apply signBit_preserved _ _ true (near _ _)
    norm_num [field,vertex,signed,abs_of_nonneg]
  have xhi (j k : ℕ) : p n j k 0=1 := by
    simp only [p,sample,coord_end hn]
    apply signBit_preserved _ _ true (near _ _)
    norm_num [field,vertex,signed,abs_of_nonneg]
  have ylo (i k : ℕ) : p i 0 k 1=0 := by
    simp only [p,sample,coord_zero]
    apply signBit_preserved _ _ false (near _ _)
    norm_num [field,vertex,signed,show (1:Fin 3)≠0 by decide]
  have yhi (i k : ℕ) : p i n k 1=1 := by
    simp only [p,sample,coord_end hn]
    apply signBit_preserved _ _ true (near _ _)
    norm_num [field,vertex,signed,show (1:Fin 3)≠0 by decide]
  have zlo (i j : ℕ) : p i j 0 2=0 := by
    simp only [p,sample,coord_zero]
    apply signBit_preserved _ _ false (near _ _)
    norm_num [field,vertex,signed,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  have zhi (i j : ℕ) : p i j n 2=1 := by
    simp only [p,sample,coord_end hn]
    apply signBit_preserved _ _ true (near _ _)
    norm_num [field,vertex,signed,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  simpa only [sub_self] using oriented_box p n 1 1 xlo xhi ylo yhi zlo zhi

noncomputable def slab (right : Bool) (p : Point) : Point := (half right p.1,p.2)

/-- The two neighboring half-solids have oriented charges -1 and +1,
respectively, for every admissible perturbation and every positive resolution. -/
theorem local_charge (g : Field) (near : ∀ p i, |g p i-field p i|≤1/2)
    (right : Bool) (n : ℕ) (hn : 0<n) :
    box (sample (g ∘ slab right) n) n n n = if right then 1 else -1 := by
  let p := sample (g ∘ slab right) n
  have xlo (j k) : p 0 j k 0=digit (!right) := by
    simp only [p,sample,coord_zero,Function.comp_apply]
    apply signBit_preserved _ _ _ (near _ _)
    cases right <;> norm_num [slab,field,half,vertex,signed,abs_of_nonneg]
  have xhi (j k) : p n j k 0=digit right := by
    simp only [p,sample,coord_end hn,Function.comp_apply]
    apply signBit_preserved _ _ _ (near _ _)
    cases right <;> norm_num [slab,field,half,vertex,signed,abs_of_nonneg]
  have ylo (i k) : p i 0 k 1=0 := by
    simp only [p,sample,coord_zero,Function.comp_apply]
    apply signBit_preserved _ _ false (near _ _)
    norm_num [slab,field,vertex,signed,show (1:Fin 3)≠0 by decide]
  have yhi (i k) : p i n k 1=1 := by
    simp only [p,sample,coord_end hn,Function.comp_apply]
    apply signBit_preserved _ _ true (near _ _)
    norm_num [slab,field,vertex,signed,show (1:Fin 3)≠0 by decide]
  have zlo (i j) : p i j 0 2=0 := by
    simp only [p,sample,coord_zero,Function.comp_apply]
    apply signBit_preserved _ _ false (near _ _)
    norm_num [slab,field,vertex,signed,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  have zhi (i j) : p i j n 2=1 := by
    simp only [p,sample,coord_end hn,Function.comp_apply]
    apply signBit_preserved _ _ true (near _ _)
    norm_num [slab,field,vertex,signed,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  change box p n n n=_
  rw [oriented_box p n (digit (!right)) (digit right) xlo xhi ylo yhi zlo zhi]
  cases right <;> rfl

end PhysicalPnp.RobustBoundary.Cancellation
